import PortRead

/-! The identity and inactive columns are built without unit-cost index arithmetic. -/
namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun
open SinglePortStart ParityPad ParityBridge
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x : Ctrl F P} {i j : Nat}

structure AtPad (u : Input F P) (x : Ctrl F P) (i j pc' k : Nat) : Prop where
  pc : x.pc = pc'
  frame : Frame sc u x
  ptr : x.index 6 = loc u i (u.n+j)
  row : x.index 7 = i
  num : x.index 9 = j
  last : x.index 10 = loc u i (u.n+3*j)
  data : Fill u x.field i (u.n+k)

theorem beginPad (h : AtPair sc u x i u.g) :
    ∃ y, Segment (runL tail sc u) x y 3 ∧ AtPad sc u y i 0 48 0 := by
  let a := jump x 46
  let b := idx a 47 10 (x.index 6)
  let c := idx b 48 9 0
  have hg : x.index 1 = u.g := h.frame.width
  have h₁ : runL tail sc u x = .step a := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,h.pc,hg,h.num,a,jump]
  have h₂ : runL tail sc u a = .step b := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,jump,b,idx]
  have h₃ : runL tail sc u b = .step c := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,b,c,idx]
  exact ⟨c,.go h₁ (.go h₂ (.go h₃ (.stay _))),rfl,h.frame.keep rfl rfl rfl rfl rfl rfl,
    h.ptr,h.row,rfl,h.ptr,h.data⟩

theorem testPad (h : AtPad sc u x i j 48 j) (hi : i < u.m) (hj : j < u.m) :
    ∃ y t, Segment (runL tail sc u) x y t ∧ t ≤ 4 ∧ AtPad sc u y i j 54 (j+1) := by
  let a := jump x 49
  have hm : x.index 0 = u.m := h.frame.height
  have h₁ : runL tail sc u x = .step a := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,h.pc,hm,h.num,
          Nat.not_le.mpr hj,a,jump]
  have hspan : u.n+j < span u := by unfold span; omega
  have miss (ne : i ≠ j) : Fill u x.field i (u.n+(j+1)) := by
    rw [← Nat.add_assoc]
    exact h.data.skip hspan (by rw [matrix, ite_eq_left hi,ite_eq_right (by omega),ite_eq_right (by omega)])
  by_cases le : i ≤ j
  · let b := jump a 51
    have h₂ : runL tail sc u a = .step b := by
      simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,b,jump,h.num,h.row,le]
    by_cases back : j ≤ i
    · let c := jump b 53
      let d := fld c 54 (loc u i (u.n+j)) 1
      have h₃ : runL tail sc u b = .step c := by
        simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,b,c,jump,h.num,h.row,back]
      have h₄ : runL tail sc u c = .step d := by
        simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,b,c,d,jump,fld,h.ptr]
      refine ⟨d,4,.go h₁ (.go h₂ (.go h₃ (.go h₄ (.stay _)))),by decide,
        rfl,h.frame.keep rfl rfl rfl rfl rfl rfl,h.ptr,h.row,h.num,h.last,?_⟩
      rw [← Nat.add_assoc]
      exact h.data.push hspan (by rw [matrix,ite_eq_left hi,ite_eq_right (by omega),ite_eq_left (by omega)])
    · let c := jump b 52
      let d := jump c 54
      have h₃ : runL tail sc u b = .step c := by
        simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,b,c,jump,h.num,h.row,back]
      have h₄ : runL tail sc u c = .step d := by
        simp [runL,step,code,program,loader,List.getD,decode,c,d,jump]
      exact ⟨d,4,.go h₁ (.go h₂ (.go h₃ (.go h₄ (.stay _)))),by decide,
        rfl,h.frame.keep rfl rfl rfl rfl rfl rfl,h.ptr,h.row,h.num,h.last,miss (by omega)⟩
  · let b := jump a 50
    let c := jump b 54
    have h₂ : runL tail sc u a = .step b := by
      simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,b,jump,h.num,h.row,le]
    have h₃ : runL tail sc u b = .step c := by
      simp [runL,step,code,program,loader,List.getD,decode,b,c,jump]
    exact ⟨c,3,.go h₁ (.go h₂ (.go h₃ (.stay _))),by decide,
      rfl,h.frame.keep rfl rfl rfl rfl rfl rfl,h.ptr,h.row,h.num,h.last,miss (by omega)⟩

theorem nextPad (h : AtPad sc u x i j 54 (j+1)) :
    ∃ y, Segment (runL tail sc u) x y 6 ∧ AtPad sc u y i (j+1) 48 (j+1) := by
  let a := idx x 55 6 (x.index 6+1)
  let b := idx a 56 10 (x.index 10+1)
  let c := idx b 57 10 (x.index 10+1+1)
  let d := idx c 58 10 (x.index 10+1+1+1)
  let e := idx d 59 9 (j+1)
  let f := jump e 48
  have h₁ : runL tail sc u x = .step a := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,h.pc,a,idx]
  have h₂ : runL tail sc u a = .step b := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,b,idx,ParityMachine.put]
  have h₃ : runL tail sc u b = .step c := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,b,c,idx,ParityMachine.put]
  have h₄ : runL tail sc u c = .step d := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,c,d,idx,ParityMachine.put]
  have h₅ : runL tail sc u d = .step e := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,b,c,d,e,idx,ParityMachine.put,h.num]
  have h₆ : runL tail sc u e = .step f := by
    simp [runL,step,code,program,loader,List.getD,decode,e,f,idx,jump]
  refine ⟨f,.go h₁ (.go h₂ (.go h₃ (.go h₄ (.go h₅ (.go h₆ (.stay _)))))),rfl,
    h.frame.keep rfl rfl rfl rfl rfl rfl,?_,h.row,rfl,?_,h.data⟩
  · change x.index 6 + 1 = _
    rw [h.ptr]
    unfold loc
    omega
  · change x.index 10 + 1 + 1 + 1 = _
    rw [h.last]
    unfold loc
    omega

theorem padLoop (h : AtPad sc u x i j 48 j) (hi : i < u.m) (k : Nat) (hk : j+k=u.m) :
    ∃ y t, Segment (runL tail sc u) x y t ∧ t ≤ 10*k ∧ AtPad sc u y i u.m 48 u.m := by
  induction k generalizing x j with
  | zero =>
    rw [Nat.add_zero] at hk
    subst j
    exact ⟨_,0,.stay _,by omega,h⟩
  | succ k ih =>
    obtain ⟨a,t,p,ht,ha⟩ := testPad tail sc h hi (by omega)
    obtain ⟨b,q,hb⟩ := nextPad tail sc ha
    obtain ⟨c,s,r,hs,hc⟩ := ih (j:=j+1) hb (by omega)
    exact ⟨_,_,join p (join q r),by omega,hc⟩

theorem finishPad (h : AtPad sc u x i u.m 48 u.m) :
    ∃ y, Segment (runL tail sc u) x y 4 ∧ AtRow sc u y (i+1) := by
  let a := jump x 60
  let b := idx a 61 6 (x.index 10)
  let c := idx b 62 7 (i+1)
  let d := jump c 34
  have hm : x.index 0 = u.m := h.frame.height
  have h₁ : runL tail sc u x = .step a := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,h.pc,hm,h.num,a,jump]
  have h₂ : runL tail sc u a = .step b := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,b,jump,idx]
  have h₃ : runL tail sc u b = .step c := by
    simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,a,b,c,jump,idx,ParityMachine.put,h.row]
  have h₄ : runL tail sc u c = .step d := by
    simp [runL,step,code,program,loader,List.getD,decode,c,d,idx,jump]
  refine ⟨d,.go h₁ (.go h₂ (.go h₃ (.go h₄ (.stay _)))),rfl,
    h.frame.keep rfl rfl rfl rfl rfl rfl,?_,rfl,h.data.finishRow⟩
  change x.index 10 = _
  rw [h.last]
  unfold loc
  rw [Nat.succ_mul i, Nat.add_zero]
  rfl

#print axioms padLoop
#print axioms finishPad
end PortController

