import WordBootRank
import WordCPUStage

/-! Constant-word score tie-break for the first pivot. Both original
radix tags are represented by natural endpoints, never materialized. -/
namespace WordBootAuxCPU
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode

local instance (i j k l : Nat) : Decidable (WordBootRank.auxOrder i j k l) :=
  inferInstanceAs (Decidable (k<i ∨ i=k ∧ j≤l))

def code (p yes no : Nat) : List Code :=
  [.ordinary (.le (.reg 3) (.reg 1) (p+2)),
   .ordinary (.jump no),
   .ordinary (.le (.reg 1) (.reg 3) (p+4)),
   .ordinary (.jump yes),
   .ordinary (.le (.reg 2) (.reg 4) yes),
   .ordinary (.jump no)]

structure Placed (pr : List Code) (p yes no : Nat) : Prop where
  atCode : ∀ j<6, pr.getD (p+j) (.ordinary .abort) = (code p yes no).getD j (.ordinary .abort)

variable {b f : Nat} {F : Type} [Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {pr : List Code} {p yes no : Nat}

def atPC (σ : State b f) (H : File b) (pc : Nat) : Machine b f := ⟨go σ pc,H⟩

theorem inst {pc : Nat} {op : Inst} {R : Next b f}
    (room : Small b pc) (entry : pr.getD pc (.ordinary .abort) = .ordinary op)
    (result : dispatch C I.data (go σ pc) op = R) :
    Tick C I pr (atPC σ H pc) (lift H R) 1 := by
  unfold Tick Native.fetch atPC
  change Do C I (go σ pc) H (pr.getD (idx b pc).val _) _ _
  rw [idx_eq room,entry,←result]
  exact .core _

theorem jumpAt {pc dest : Nat} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .ordinary (.jump dest)) :
    Tick C I pr (atPC σ H pc) (.step (atPC σ H dest)) 1 :=
  inst room entry rfl

theorem leAt {pc a c dest : Nat} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .ordinary (.le (.reg a) (.reg c) dest)) :
    Tick C I pr (atPC σ H pc)
      (.step (atPC σ H (if labelAt σ (.reg a) ≤ labelAt σ (.reg c) then dest else pc+1))) 1 := by
  apply inst room entry (R:=.step _)
  have a' : labelAt (go σ pc) (.reg a) = labelAt σ (.reg a) := rfl
  have c' : labelAt (go σ pc) (.reg c) = labelAt σ (.reg c) := rfl
  change Next.step (if labelAt (go σ pc) (.reg a) ≤ labelAt (go σ pc) (.reg c)
      then go (go σ pc) dest else next (go σ pc)) = _
  rw [a',c']
  simp only [next,go,idx_eq room]
  split <;> rfl

theorem tie_break (layout : Placed pr p yes no) (room : Small b (p+5))
    (i : Nat) (j : Nat) (k : Nat) (l : Nat)
    (a : labelAt σ (.reg 1) = i) (b' : labelAt σ (.reg 2) = j)
    (c : labelAt σ (.reg 3) = k) (d : labelAt σ (.reg 4) = l) :
    ∃ q, Run C I pr (atPC σ H p)
      (.step (atPC σ H (if WordBootRank.auxOrder i j k l then yes else no))) q ∧ q ≤ 4 := by
  have pc (e : Nat) (he : e ≤ 5) : Small b (p+e) := room.down (by omega)
  have t0 := leAt (C:=C) (I:=I) (H:=H) (σ:=σ)
    (a:=3) (c:=1) (dest:=p+2) (show Small b p from room.down (by omega))
    (layout.atCode 0 (by decide))
  rw [a,c] at t0
  by_cases klt : k ≤ i
  · simp only [ite_eq_left klt] at t0
    have t2 := leAt (C:=C) (I:=I) (H:=H) (σ:=σ)
      (a:=1) (c:=3) (dest:=p+4) (pc 2 (by decide)) (layout.atCode 2 (by decide))
    rw [a,c] at t2
    by_cases ilt : i ≤ k
    · have eq : i=k := by omega
      simp only [ite_eq_left ilt] at t2
      have t4 := leAt (C:=C) (I:=I) (H:=H) (σ:=σ)
        (a:=2) (c:=4) (dest:=yes) (pc 4 (by decide)) (layout.atCode 4 (by decide))
      rw [b',d] at t4
      by_cases jlt : j ≤ l
      · have verdict : WordBootRank.auxOrder i j k l := .inr ⟨eq,jlt⟩
        rw [ite_eq_left jlt] at t4
        rw [ite_eq_left verdict]
        exact ⟨3,.more t0 (.more t2 (.one t4)),by decide⟩
      · have verdict : ¬WordBootRank.auxOrder i j k l := by unfold WordBootRank.auxOrder; omega
        rw [ite_eq_right jlt] at t4
        rw [ite_eq_right verdict]
        have t5 := jumpAt (C:=C) (I:=I) (H:=H) (σ:=σ) (pc 5 (by decide))
          (layout.atCode 5 (by decide))
        exact ⟨4,.more t0 (.more t2 (.more t4 (.one t5))),by decide⟩
    · have verdict : WordBootRank.auxOrder i j k l := .inl (by omega)
      rw [ite_eq_right ilt] at t2
      rw [ite_eq_left verdict]
      have t3 := jumpAt (C:=C) (I:=I) (H:=H) (σ:=σ) (pc 3 (by decide))
        (layout.atCode 3 (by decide))
      exact ⟨3,.more t0 (.more t2 (.one t3)),by decide⟩
  · have verdict : ¬WordBootRank.auxOrder i j k l := by unfold WordBootRank.auxOrder; omega
    rw [ite_eq_right klt] at t0
    rw [ite_eq_right verdict]
    have t1 := jumpAt (C:=C) (I:=I) (H:=H) (σ:=σ) (pc 1 (by decide))
      (layout.atCode 1 (by decide))
    exact ⟨2,.more t0 (.one t1),by decide⟩

#print axioms tie_break
end WordBootAuxCPU
