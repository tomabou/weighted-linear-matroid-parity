import PortMemory

/-!
Executable RAM loader at PCs 32..62. Integer and field addresses are
disjoint banks, so a field write to address 0 never overwrites m.
Two columns per input weight are read; each penalty identity coordinate is
written only if nonzero. The cursor advances by three over the padding
for each identity column (one penalty and two inactive launch slots).
-/
namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun
open SinglePortStart ParityPad ParityBridge

set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def loader (tail : Program) : Program :=
  [.lit (.reg 6) 0,                        -- 32: cursor
   .lit (.reg 7) 0,                        -- 33: i
   .le (.reg 0) (.reg 7) 63,               -- 34: loop over rows
   .lit (.reg 8) 0,                        -- 35: actual input column
   .lit (.reg 9) 0,                        -- 36: pair index
   .le (.reg 1) (.reg 9) 46,               -- 37
   .entry (.ptr 6) (.reg 7) (.reg 8),      -- 38
   .inc (.reg 6) (.reg 6),
   .inc (.reg 8) (.reg 8),
   .entry (.ptr 6) (.reg 7) (.reg 8),      -- 41
   .inc (.reg 6) (.reg 6),
   .inc (.reg 8) (.reg 8),
   .inc (.reg 9) (.reg 9),
   .jump 37,                               -- 45
   .mov (.reg 10) (.reg 6),                -- 46: cursor for next row
   .lit (.reg 9) 0,
   .le (.reg 0) (.reg 9) 60,               -- 48: penalty identity
   .le (.reg 7) (.reg 9) 51,
   .jump 54,
   .le (.reg 9) (.reg 7) 53,               -- 51
   .jump 54,
   .one (.ptr 6),
   .inc (.reg 6) (.reg 6),                 -- 54
   .inc (.reg 10) (.reg 10),
   .inc (.reg 10) (.reg 10),
   .inc (.reg 10) (.reg 10),
   .inc (.reg 9) (.reg 9),
   .jump 48,                               -- 59
   .mov (.reg 6) (.reg 10),
   .inc (.reg 7) (.reg 7),
   .jump 34] ++ tail                       -- 62

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x : Ctrl F P} {i j : Nat}

abbrev runL (u : Input F P) := step (loader tail) sc u

def Frame (u : Input F P) (x : Ctrl F P) : Prop :=
  Entry sc u {x with pc := 32, field := fun _ => 0}

omit [DecidableEq F] in
theorem Frame.keep {sc : Scalars P} (h : Frame sc u x) {y : Ctrl F P}
    (h0 : y.index 0 = x.index 0) (h1 : y.index 1 = x.index 1)
    (h2 : y.index 2 = x.index 2) (h4 : y.index 4 = x.index 4)
    (hv : y.value = x.value) (hr : y.result = x.result) : Frame sc u y :=
  ⟨rfl, h0.trans h.height, h1.trans h.width, h2.trans h.zero, h4.trans h.count,
  (congrFun hv 0).trans h.radius, (congrFun hv 2).trans h.zeroW,
  (congrFun hv 3).trans h.unitW, (congrFun hv 4).trans h.large,
  (congrFun hv 5).trans h.high, (congrFun hv 6).trans h.low, fun _ => rfl,hr.trans h.empty⟩

structure AtRow (u : Input F P) (x : Ctrl F P) (i : Nat) : Prop where
  pc : x.pc = 34
  frame : Frame sc u x
  ptr : x.index 6 = loc u i 0
  row : x.index 7 = i
  data : Fill u x.field i 0

structure AtPair (u : Input F P) (x : Ctrl F P) (i j : Nat) : Prop where
  pc : x.pc = 37
  frame : Frame sc u x
  ptr : x.index 6 = loc u i (2*j)
  row : x.index 7 = i
  col : x.index 8 = 2*j
  num : x.index 9 = j
  data : Fill u x.field i (2*j)

theorem beginLoader (h : Entry sc u x) :
    ∃ y, Segment (runL tail sc u) x y 2 ∧ AtRow sc u y 0 := by
  let a := idx x 33 6 0
  let b := idx a 34 7 0
  have h₁ : runL tail sc u x = .step a := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,h.pc,a,idx]
  have h₂ : runL tail sc u a = .step b := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,b,idx]
  refine ⟨b, .go h₁ (.go h₂ (.stay _)), rfl, ?_, ?_, rfl, Fill.begin h.clean⟩
  · exact ⟨rfl,h.height,h.width,h.zero,h.count,h.radius,h.zeroW,h.unitW,
      h.large,h.high,h.low,fun _ => rfl,h.empty⟩
  · change 0 = 0 * span u + 0
    simp

theorem beginRow (h : AtRow sc u x i) (hi : i < u.m) :
    ∃ y, Segment (runL tail sc u) x y 3 ∧ AtPair sc u y i 0 := by
  let a := jump x 35
  let b := idx a 36 8 0
  let c := idx b 37 9 0
  have hm : x.index 0 = u.m := h.frame.height
  have h₁ : runL tail sc u x = .step a := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,h.pc,hm,h.row,
          Nat.not_le.mpr hi,a,jump]
  have h₂ : runL tail sc u a = .step b := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,jump,b,idx]
  have h₃ : runL tail sc u b = .step c := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,b,c,idx]
  exact ⟨c,.go h₁ (.go h₂ (.go h₃ (.stay _))),rfl,h.frame.keep rfl rfl rfl rfl rfl rfl,
    h.ptr,h.row,rfl,rfl,h.data⟩

theorem entryPair (h : AtPair sc u x i j) (hi : i < u.m) (hj : j < u.g) :
    ∃ y, Segment (runL tail sc u) x y 9 ∧ AtPair sc u y i (j+1) := by
  let a := jump x 38
  let b := fld a 39 (loc u i (2*j)) (u.a i (2*j))
  let c := idx b 40 6 (loc u i (2*j+1))
  let d := idx c 41 8 (2*j+1)
  let e := fld d 42 (loc u i (2*j+1)) (u.a i (2*j+1))
  let f := idx e 43 6 (loc u i (2*(j+1)))
  let g := idx f 44 8 (2*(j+1))
  let v := idx g 45 9 (j+1)
  let y := jump v 37
  have hg : x.index 1 = u.g := h.frame.width
  have h₁ : runL tail sc u x = .step a := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,h.pc,hg,h.num,
          Nat.not_le.mpr hj,a,jump]
  have l : 2*j < u.n := by unfold Input.n; omega
  have r : 2*j+1 < u.n := by unfold Input.n; omega
  have h₂ : runL tail sc u a = .step b := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,jump,h.row,h.col,
          h.ptr,b,fld,hi,l]
  have h₃ : runL tail sc u b = .step c := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,jump,b,fld,
          c,idx,h.ptr,loc,Nat.add_assoc]
  have h₄ : runL tail sc u c = .step d := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,jump,b,fld,
          c,d,idx,h.col,ParityMachine.put]
  have h₅ : runL tail sc u d = .step e := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,jump,b,fld,
          c,d,e,idx,h.row,ParityMachine.put,hi,r]
  have h₆ : runL tail sc u e = .step f := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,
          e,d,c,f,fld,idx,ParityMachine.put,loc,Nat.mul_add,Nat.add_assoc]
  have h₇ : runL tail sc u f = .step g := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,
          f,e,d,g,fld,idx,ParityMachine.put,Nat.mul_add,Nat.add_assoc]
  have h₈ : runL tail sc u g = .step v := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,jump,b,fld,
          c,d,e,f,g,v,idx,ParityMachine.put,h.num]
  have h₉ : runL tail sc u v = .step y := by
    simp [runL,step,code,program,loader,List.getD,decode,v,y,jump,idx]
  have input := h.data.push (v:=u.a i (2*j)) (by unfold span; omega)
    (by rw [matrix,ite_eq_left hi,ite_eq_left l])
  have done := input.push (v:=u.a i (2*j+1)) (by unfold span; omega)
    (by rw [matrix,ite_eq_left hi,ite_eq_left r])
  refine ⟨y, .go h₁ (.go h₂ (.go h₃ (.go h₄ (.go h₅ (.go h₆ (.go h₇ (.go h₈
    (.go h₉ (.stay _))))))))),rfl,h.frame.keep rfl rfl rfl rfl rfl rfl,
    rfl,h.row,rfl,rfl,?_⟩
  rw [show 2*(j+1)=2*j+1+1 by omega]
  exact done

theorem inputRow (h : AtPair sc u x i j) (hi : i < u.m) (k : Nat) (hk : j+k=u.g) :
    ∃ y, Segment (runL tail sc u) x y (9*k) ∧ AtPair sc u y i u.g := by
  induction k generalizing x j with
  | zero =>
    rw [Nat.add_zero] at hk
    subst j
    exact ⟨_,.stay _,h⟩
  | succ k ih =>
    obtain ⟨a,s,ha⟩ := entryPair tail sc h hi (by omega)
    obtain ⟨b,t,hb⟩ := ih (j:=j+1) ha (by omega)
    rw [Nat.mul_succ]
    exact ⟨_,join s t,hb⟩

#print axioms beginLoader
#print axioms inputRow
end PortController

