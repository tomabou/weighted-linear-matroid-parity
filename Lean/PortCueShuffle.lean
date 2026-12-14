import PortCueDiamond
import PortCueFacts

/-! Replace the canonical stable height order by any topological
permutation. Neither access success nor the final sparse store is
assumed of the emitted list. -/
namespace PortCue
open Lean.Grind ParityCode
open PortChart.Exit (Station Books)
open PortChart.Exit.Sweeper (Cue Plays order deck lane stage card axisCol stageEq scheduling)
open ForestLine.Executable (Frontline Desk Book)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} {f : Frontline F P} {e a b : Cue} {es : List Cue}
  {u : Input F P} {w : Books P} {xs : List Nat} {i j k N : Nat}
open FiveStore (Store)
variable {cs ps ds : List Cue} {s z : Store F}

theorem Facts.topology (h : Facts f es) : es.Pairwise (fun a b=>b.target≠a.stem) := by
  apply h.sorted.imp_of_mem
  intro x y hx _ le e
  have lt := h.up x hx
  rw [e] at le
  exact Nat.not_le_of_lt lt le

theorem Facts.restrict (h : Facts f es) (sub : cs.Sublist es) : Facts f cs :=
  ⟨h.unique.sublist (sub.map _),fun _ m=>h.block _ (sub.subset m),
   fun _ a _ b=>h.equiv _ (sub.subset a) _ (sub.subset b),
   fun _ m=>h.up _ (sub.subset m),h.sorted.sublist sub,fun _ m=>h.roles _ (sub.subset m)⟩

theorem Facts.different (h : Facts f es) (m : a∈es) (n : b∈es) : a.target≠b.donor := by
  intro eq
  exact (h.roles b n).1 (eq ▸ (h.roles a m).2)

variable [Field F] [DecidableEq F]

theorem pull (path : Plays N s (ps++e::ds) z)
    (ind : ∀ a∈ps,Avoid a e ∧ Avoid e a) :
    Plays N s (e::(ps++ds)) z := by
  induction ps generalizing s with
  | nil => exact path
  | cons a ps ih =>
    rw [List.cons_append] at path
    cases path with
    | fire legal fire rest =>
      have q := ih rest (fun b m=> ind _ (List.mem_cons_of_mem _ m))
      obtain ⟨x,y⟩ := ind _ List.mem_cons_self
      cases q with
      | fire ok yes tail =>
        obtain ⟨v,early,late⟩ := interchange x y fire yes
        exact .fire ok early (.fire legal late tail)

theorem reorganize (h : Facts f es) (perm : cs.Perm es)
    (ok : cs.Pairwise (fun a b=>b.target≠a.stem)) (play : Plays N s es z) :
    Plays N s cs z := by
  induction cs generalizing es s with
  | nil =>
    have eq := List.Perm.eq_nil perm.symm
    rw [eq] at play
    exact play
  | cons e cs ih =>
    obtain ⟨ps,ds,eq⟩ := List.mem_iff_append.mp (perm.subset List.mem_cons_self)
    subst es
    have rest := (perm.trans List.perm_middle).cons_inv
    obtain ⟨first,following⟩ := List.pairwise_cons.mp ok
    have sub : (ps++ds).Sublist (ps++e::ds) :=
      (List.Sublist.cons e (List.Sublist.refl ds)).append_left ps
    have ind (a) (m : a∈ps) : Avoid a e ∧ Avoid e a := by
      have ae : a∈(ps++e::ds) := List.mem_append.mpr (.inl m)
      have ee : e∈(ps++e::ds) := List.mem_append.mpr (.inr List.mem_cons_self)
      have ne : a.target≠e.target := by
        have un := h.unique
        unfold List.Nodup at un
        rw [List.pairwise_map] at un
        exact (List.pairwise_append.mp un).2.2 a m e List.mem_cons_self
      exact ⟨⟨h.different ae ee,first _ (rest.symm.subset (List.mem_append.mpr (.inl m))),ne⟩,
        ⟨h.different ee ae,(List.pairwise_append.mp h.topology).2.2 a m e List.mem_cons_self,
          ne.symm⟩⟩
    cases pull play ind with
    | fire legal success tail =>
      exact .fire legal success (ih (h.restrict sub) rest following tail)

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem shuffle (h : Station sc u f w) (perm : cs.Perm (deck f (order f)))
    (ok : cs.Pairwise (fun a b=>b.target≠a.stem))
    (play : Plays N s (deck f (order f)) z) : Plays N s cs z :=
  reorganize (facts h) perm ok play

#print axioms Facts.topology
#print axioms Facts.restrict
#print axioms Facts.different
#print axioms pull
#print axioms reorganize
#print axioms shuffle

end PortCue
