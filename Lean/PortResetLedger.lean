import PortMicro
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An actual transcript delta, not a declared accounting token, pays for
the rebuild instruction sequence. Both explicit and automatic cases
are recognized from the FiveStoreBudget semantics. The pre-rebuild
store is the old one for .reset, the post-edit one for rotation.
-/
namespace PortResetLedger
open Lean.Grind PortPrefix FiveStoreBudget
open FiveStore (Op Store reset initial width)
variable {F P : Type} [Field F] [DecidableEq F] {s t z : Store F}
  {b k l n m : Nat} {o : Op F} {xs : List (Op F)}

inductive Trigger (b : Nat) (s : Store F) : Op F → Store F → Prop where
  | manual : Trigger b s .reset s
  | automatic {o : Op F} {z : Store F} (step : FiveStore.step s o=some z)
      (pos : 0<b) (full : b≤width z) : Trigger b s o z

theorem Trigger.tick_eq (h : Trigger b s o z) : tick b s o=some (reset z,1) := by
  cases h with
  | manual =>
    have no : ¬ (0<b ∧ b≤width (reset s)) := by
      change ¬(0<b ∧ b≤0)
      omega
    rw [tick,FiveStore.step,Option.map_some,rotate,if_neg no]
    rfl
  | @automatic o z step pos full =>
    have regular : force o=0 := by
      cases o with
      | reset =>
        rw [FiveStore.step] at step
        cases step
        change b≤0 at full
        omega
      | _ => rfl
    rw [tick,step,Option.map_some,rotate,if_pos ⟨pos,full⟩,regular]

theorem snoc (prior : run b s xs=some (t,k)) (next : tick b t o=some (z,l)) :
    run b s (xs++[o])=some (z,k+l) := by
  induction xs generalizing s k with
  | nil =>
    rw [run] at prior
    cases prior
    simp [run,next]
  | cons e es ih =>
    rw [run] at prior
    rw [List.cons_append,run]
    cases a : tick b s e with
    | none => rw [a] at prior; contradiction
    | some pair =>
      obtain ⟨r,c⟩ := pair
      rw [a] at prior
      rw [Option.bind_some] at prior ⊢
      cases q : run b r es with
      | none => rw [q] at prior; contradiction
      | some pair =>
        obtain ⟨v,d⟩ := pair
        rw [q,Option.map_some] at prior
        cases prior
        rw [ih q,Option.map_some,Nat.add_assoc]

def Triggered (n : Nat) (v w : Book F P) (z : Store F) : Prop :=
  ∃ s o, v.initial=w.initial ∧ w.log.edits=v.log.edits++[o] ∧
    run (FiveBound.width n) (initial v.initial) v.log.edits=some (s,v.resets) ∧
    Trigger (FiveBound.width n) s o z

variable {v w : Book F P}

theorem Triggered.computed (h : Triggered n v w z) :
    run (FiveBound.width n) (initial w.initial) w.log.edits=some (reset z,v.resets+1) := by
  obtain ⟨_,_,eq,edits,prior,call⟩ := h
  rw [←eq,edits]
  exact snoc prior call.tick_eq

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]

theorem Triggered.counted (h : Triggered n v w z) (ok : Certified m n w) :
    w.resets=v.resets+1 := by
  obtain ⟨_,eq⟩ := ok.stored
  rw [h.computed] at eq
  exact (Prod.mk.inj (Option.some.inj eq)).2.symm

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem Triggered.due (h : Triggered n v w z) (ok : Certified m n w) :
    (diff (spent n w) (spent n v)).rebuilds=1 ∧
    (diff (tab n w) (spent n v)).rebuilds=1 := by
  change w.resets-v.resets=1 ∧ w.resets-v.resets=1
  rw [h.counted ok]
  omega

#print axioms Trigger.tick_eq
#print axioms snoc
#print axioms Triggered.computed
#print axioms Triggered.due
end PortResetLedger
