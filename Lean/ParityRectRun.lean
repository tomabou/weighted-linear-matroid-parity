import ParityRectSpec
import ParitySquare

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Deterministic rectangular rank-two program. Compute each determinant
using four bounded reads. Keep a one-word occupancy flag and the index
of the least-weight usable pair so far, replacing on ties. -/
namespace ParityRectRun
open Lean.Grind ParityMachine ParityCode ParityRectSpec ParitySquare
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-- Integer registers 1..8 hold g, zero, one, i, 2i, 2i+1, best, occupied.
The field and weight registers have independent address spaces. -/
def prog : Program :=
  [.lit (.reg 3) 1,                         -- 0
   .le (.reg 1) (.reg 4) 21,
   .inc (.reg 6) (.reg 5),
   .entry (.reg 0) (.reg 2) (.reg 5),
   .entry (.reg 1) (.reg 3) (.reg 6),
   .prod (.reg 0) (.reg 0) (.reg 1),       -- 5
   .entry (.reg 1) (.reg 2) (.reg 6),
   .entry (.reg 2) (.reg 3) (.reg 5),
   .prod (.reg 1) (.reg 1) (.reg 2),
   .minus (.reg 0) (.reg 0) (.reg 1),
   .iszero (.reg 0) 18,                    -- 10
   .le (.reg 8) (.reg 2) 16,
   .weight (.reg 0) (.reg 4),
   .weight (.reg 1) (.reg 7),
   .leW (.reg 0) (.reg 1) 16,
   .jump 18,                               -- 15
   .mov (.reg 7) (.reg 4),
   .lit (.reg 8) 1,
   .inc (.reg 4) (.reg 4),
   .inc (.reg 5) (.reg 6),
   .jump 1,                                -- 20
   .le (.reg 8) (.reg 2) 24,
   .emit (.reg 7),
   .yes,
   .no]

variable {σ F P O : Type}

inductive Segment (c : σ → Op σ F O) : σ → σ → Nat → Prop
  | stay (x) : Segment c x x 0
  | go {x y z n} : c x = .step y → Segment c y z n → Segment c x z (n+1)

theorem chain {c : σ → Op σ F O} {x y : σ} {n t : Nat} {o : O}
    (h : Segment c x y n) (w : Walk c y t o) : Walk c x (t+n) o := by
  induction h with
  | stay => exact w
  | go e _ ih => exact .step e (ih w)

variable {x : Ctrl F P} {i : Nat} {a : Option Nat} {u : Input F P}

def jump (x : Ctrl F P) (pc : Nat) := { x with pc }
def idx (x : Ctrl F P) (pc dst v : Nat) :=
  { x with pc, index := ParityMachine.put x.index dst v }
def fld (x : Ctrl F P) (pc dst : Nat) (v : F) :=
  { x with pc, field := ParityMachine.put x.field dst v }
def val (x : Ctrl F P) (pc dst : Nat) (v : P) :=
  { x with pc, value := ParityMachine.put x.value dst v }

structure Stable (u : Input F P) (x : Ctrl F P) (i : Nat) : Prop where
  size : x.index 1 = u.g
  zero : x.index 2 = 0
  one : x.index 3 = 1
  num : x.index 4 = i
  col : x.index 5 = 2*i
  empty : x.result = []

def Best (x : Ctrl F P) (i : Nat) : Option Nat → Prop
  | none => x.index 8 = 0
  | some j => x.index 8 = 1 ∧ x.index 7 = j ∧ j < i

theorem older (h : Best x i a) : Best x (i+1) a := by
  cases a with
  | none => exact h
  | some j => exact ⟨h.1,h.2.1,Nat.lt_succ_of_lt h.2.2⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    (sc : Scalars P)

theorem calcDet (hm : u.m = 2) (hi : i < u.g) (hc : x.pc = 1)
    (st : Stable u x i) (hb : Best x i a) :
    ∃ y, Segment (code prog sc u) x y 9 ∧ y.pc = 10 ∧ Stable u y i ∧
      Best y i a ∧ y.index 6 = 2*i+1 ∧ y.field 0 = det u i := by
  let y₂ := jump x 2
  let y₃ := idx y₂ 3 6 (2*i+1)
  let y₄ := fld y₃ 4 0 (u.a 0 (2*i))
  let y₅ := fld y₄ 5 1 (u.a 1 (2*i+1))
  let y₆ := fld y₅ 6 0 (u.a 0 (2*i)*u.a 1 (2*i+1))
  let y₇ := fld y₆ 7 1 (u.a 0 (2*i+1))
  let y₈ := fld y₇ 8 2 (u.a 1 (2*i))
  let y₉ := fld y₈ 9 1 (u.a 0 (2*i+1)*u.a 1 (2*i))
  let y₁₀ := fld y₉ 10 0 (det u i)
  have key : ¬u.g ≤ i := Nat.not_le.mpr hi
  have c : 2*i < u.n := by unfold Input.n; omega
  have d : 2*i+1 < u.n := by unfold Input.n; omega
  have h1 : code prog sc u x = .step y₂ := by
    simp [code,prog,List.getD,decode,Adr.atReg,hc,st.size,st.num,key,y₂,jump]
  have h2 : code prog sc u y₂ = .step y₃ := by
    simp [code,prog,List.getD,decode,Adr.atReg,y₂,jump,st.col,y₃,idx]
  have h3 : code prog sc u y₃ = .step y₄ := by
    simp [code,prog,List.getD,decode,Adr.atReg,y₃,idx,y₂,jump,ParityMachine.put,st.zero,st.col,c,hm,y₄,fld]
  have h4 : code prog sc u y₄ = .step y₅ := by
    simp [code,prog,List.getD,decode,Adr.atReg,y₄,fld,y₃,idx,y₂,jump,ParityMachine.put,st.one,d,hm,y₅]
  have h5 : code prog sc u y₅ = .step y₆ := by
    simp [code,prog,List.getD,decode,Adr.atReg,y₅,y₄,fld,ParityMachine.put,y₆]
  have h6 : code prog sc u y₆ = .step y₇ := by
    simp [code,prog,List.getD,decode,Adr.atReg,y₆,y₅,y₄,fld,y₃,idx,y₂,jump,ParityMachine.put,st.zero,d,hm,y₇]
  have h7 : code prog sc u y₇ = .step y₈ := by
    simp [code,prog,List.getD,decode,Adr.atReg,y₇,y₆,y₅,y₄,fld,y₃,idx,y₂,jump,ParityMachine.put,st.one,st.col,c,hm,y₈]
  have h8 : code prog sc u y₈ = .step y₉ := by
    simp [code,prog,List.getD,decode,Adr.atReg,y₈,y₇,fld,ParityMachine.put,y₉]
  have h9 : code prog sc u y₉ = .step y₁₀ := by
    simp [code,prog,List.getD,decode,Adr.atReg,y₉,y₈,y₇,y₆,fld,ParityMachine.put,y₁₀,det]
  refine ⟨y₁₀,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.go h7 (.go h8
    (.go h9 (.stay _))))))))),rfl,?_,?_,rfl,rfl⟩
  · exact ⟨st.size,st.zero,st.one,st.num,st.col,st.empty⟩
  · cases a with
    | none => exact hb
    | some j => exact hb

theorem assign (hc : x.pc = 16) (st : Stable u x i) (hz : x.index 6 = 2*i+1) :
    ∃ y, Segment (code prog sc u) x y 2 ∧ y.pc = 18 ∧ Stable u y i ∧
      Best y (i+1) (some i) ∧ y.index 6 = 2*i+1 := by
  let y := idx x 17 7 i
  let z := idx y 18 8 1
  have h1 : code prog sc u x = .step y := by
    simp [code,prog,List.getD,decode,Adr.atReg,hc,y,idx,st.num]
  have h2 : code prog sc u y = .step z := by
    simp [code,prog,List.getD,decode,y,idx,z,Adr.atReg]
  exact ⟨z,.go h1 (.go h2 (.stay _)), rfl,
    ⟨st.size,st.zero,st.one,st.num,st.col,st.empty⟩,
    ⟨rfl,rfl,Nat.lt_succ_self i⟩,hz⟩

theorem choose (hi : i < u.g) (hc : x.pc = 10) (st : Stable u x i)
    (hb : Best x i a) (hz : x.index 6 = 2*i+1) (hd : x.field 0 = det u i) :
    ∃ y t, t ≤ 7 ∧ Segment (code prog sc u) x y t ∧ y.pc = 18 ∧ Stable u y i ∧
      Best y (i+1) (take u i a) ∧ y.index 6 = 2*i+1 := by
  by_cases he : det u i = 0
  · have h : code prog sc u x = .step (jump x 18) := by
      simp [code,prog,List.getD,decode,Adr.atReg,hc,hd,he,jump]
    rw [ParityRectSpec.take.eq_def,if_pos he]
    refine ⟨_,1,by decide,.go h (.stay _),rfl,⟨st.size,st.zero,st.one,st.num,st.col,st.empty⟩,?_,hz⟩
    cases a <;> exact older hb
  let y₁₁ := jump x 11
  have h1 : code prog sc u x = .step y₁₁ := by
    simp [code,prog,List.getD,decode,Adr.atReg,hc,hd,he,y₁₁,jump]
  cases a with
  | none =>
    have h2 : code prog sc u y₁₁ = .step (jump x 16) := by
      simp [code,prog,List.getD,decode,Adr.atReg,y₁₁,jump,st.zero,
        show x.index 8 = 0 from hb]
    obtain ⟨y,sy,py,iy,byy,zy⟩ := assign (x:=jump x 16) sc rfl ⟨st.size,st.zero,st.one,st.num,st.col,st.empty⟩ hz
    simp only [take,if_neg he]
    exact ⟨y,4,by decide,.go h1 (.go h2 sy),py,iy,byy,zy⟩
  | some j =>
    obtain ⟨occ,old,prev⟩ := hb
    let y₁₂ := jump x 12
    let y₁₃ := val y₁₂ 13 0 (u.weight i)
    let y₁₄ := val y₁₃ 14 1 (u.weight j)
    have h2 : code prog sc u y₁₁ = .step y₁₂ := by
      simp [code,prog,List.getD,decode,Adr.atReg,y₁₁,y₁₂,jump,st.zero,occ]
    have h3 : code prog sc u y₁₂ = .step y₁₃ := by
      simp [code,prog,List.getD,decode,Adr.atReg,y₁₂,jump,st.num,y₁₃,val,hi]
    have h4 : code prog sc u y₁₃ = .step y₁₄ := by
      simp [code,prog,List.getD,decode,Adr.atReg,y₁₃,y₁₂,jump,old,y₁₄,val,
        Nat.lt_trans prev hi]
    by_cases weak : u.weight i ≤ u.weight j
    · have h5 : code prog sc u y₁₄ = .step (jump y₁₄ 16) := by
        simp [code,prog,List.getD,decode,Adr.atReg,y₁₄,y₁₃,val,ParityMachine.put,jump,weak]
      obtain ⟨y,sy,py,iy,byy,zy⟩ := assign (x:=jump y₁₄ 16) sc rfl
        ⟨st.size,st.zero,st.one,st.num,st.col,st.empty⟩ hz
      simp only [take,if_neg he,if_pos weak]
      exact ⟨y,7,by decide,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 sy)))),py,iy,byy,zy⟩
    · have h5 : code prog sc u y₁₄ = .step (jump y₁₄ 15) := by
        simp [code,prog,List.getD,decode,Adr.atReg,y₁₄,y₁₃,val,ParityMachine.put,jump,weak]
      have h6 : code prog sc u (jump y₁₄ 15) = .step (jump y₁₄ 18) := by
        simp [code,prog,List.getD,decode,jump]
      simp only [take,if_neg he,if_neg weak]
      exact ⟨jump y₁₄ 18,6,by decide,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.stay _)))))),
        rfl,⟨st.size,st.zero,st.one,st.num,st.col,st.empty⟩,⟨occ,old,Nat.lt_succ_of_lt prev⟩,hz⟩

theorem advance (hc : x.pc = 18) (st : Stable u x i)
    (hb : Best x (i+1) a) (hz : x.index 6 = 2*i+1) :
    ∃ y, Segment (code prog sc u) x y 3 ∧ y.pc = 1 ∧ Stable u y (i+1) ∧
      Best y (i+1) a := by
  let y := idx x 19 4 (i+1)
  let z := idx y 20 5 (2*i+1+1)
  have h1 : code prog sc u x = .step y := by
    simp [code,prog,List.getD,decode,Adr.atReg,hc,y,idx,st.num]
  have h2 : code prog sc u y = .step z := by
    simp [code,prog,List.getD,decode,Adr.atReg,y,idx,z,ParityMachine.put,hz]
  have h3 : code prog sc u z = .step (jump z 1) := by
    simp [code,prog,List.getD,decode,z,idx,jump]
  refine ⟨_,.go h1 (.go h2 (.go h3 (.stay _))),rfl,
    ⟨st.size,st.zero,st.one,rfl,?_,st.empty⟩,?_⟩
  · change 2*i+1+1 = 2*(i+1)
    omega
  · cases a with
    | none => exact hb
    | some j => exact hb

theorem complete (hc : x.pc = 1) (st : Stable u x u.g) (hb : Best x u.g a) :
    ∃ t, t ≤ 4 ∧ Walk (code prog sc u) x t (out a) := by
  let y := jump x 21
  have h1 : code prog sc u x = .step y := by
    simp [code,prog,List.getD,decode,Adr.atReg,hc,y,jump,st.num,st.size]
  cases a with
  | none =>
    have h2 : code prog sc u y = .step (jump y 24) := by
      simp [code,prog,List.getD,decode,Adr.atReg,y,jump,st.zero,show x.index 8 = 0 from hb]
    refine ⟨3,by decide,.step h1 (.step h2 (.finish ?_))⟩
    simp [code,prog,List.getD,decode,jump,out]
  | some j =>
    obtain ⟨occ,prev,hj⟩ := hb
    let z := jump y 22
    let v := state x 23 [pair j]
    have h2 : code prog sc u y = .step z := by
      simp [code,prog,List.getD,decode,Adr.atReg,y,jump,st.zero,occ,z]
    have h3 : code prog sc u z = .step v := by
      simp [code,prog,List.getD,decode,Adr.atReg,z,y,jump,prev,hj,v,state,st.empty]
    refine ⟨4,by decide,.step h1 (.step h2 (.step h3 (.finish ?_)))⟩
    simp [code,prog,List.getD,decode,v,state,out]

theorem loop (hm : u.m = 2) (k : Nat) (n : i+k = u.g) (hc : x.pc = 1)
    (st : Stable u x i) (hb : Best x i (scan u i none)) :
    ∃ t, t ≤ 19*k+4 ∧ Walk (code prog sc u) x t (out (scan u u.g none)) := by
  induction k generalizing i x with
  | zero =>
    rw [Nat.add_zero] at n
    subst i
    exact complete sc hc st hb
  | succ k ih =>
    have hi : i < u.g := by omega
    obtain ⟨y,s₁,p₁,i₁,b₁,z₁,d₁⟩ := calcDet sc hm hi hc st hb
    obtain ⟨z,t,ht,s₂,p₂,i₂,b₂,z₂⟩ := choose sc hi p₁ i₁ b₁ z₁ d₁
    obtain ⟨v,s₃,p₃,i₃,b₃⟩ := advance sc p₂ i₂ b₂ z₂
    obtain ⟨j,hj,h⟩ := ih (i:=i+1) (by omega) p₃ i₃ b₃
    exact ⟨j+3+t+9,by omega,chain s₁ (chain s₂ (chain s₃ h))⟩

theorem executes (hm : u.m = 2) :
    ∃ t, t ≤ 19*u.g+5 ∧ Walk (code prog sc u) u.start t (out (scan u u.g none)) := by
  let y := idx u.start 1 3 1
  have first : code prog sc u u.start = .step y := by
    simp [code,prog,List.getD,decode,Adr.atReg,y,idx,Input.start]
  have st : Stable u y 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,h,w⟩ := loop sc hm u.g (Nat.zero_add _) rfl st (by rw [scan];rfl)
  exact ⟨t+1,by omega,.step first w⟩

#print axioms chain
#print axioms older
#print axioms calcDet
#print axioms assign
#print axioms choose
#print axioms advance
#print axioms complete
#print axioms loop
#print axioms executes
end ParityRectRun
