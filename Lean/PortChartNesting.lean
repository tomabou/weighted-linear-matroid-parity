import PortChartBare

/-!
# Child-first order and laminarity are stable under every fusion

An older mask is uniform with respect to the selected blocks.
Strictness of nesting in the time order follows from the fresh tip.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

variable {t b : Nat} {c : Cutout}

namespace Topology
variable (top : Topology w)
include top

theorem attach [IntModule P] (loc : Local a w.sets w.cs)
    (fr : a.shelf.Fresh (a.tag c t b)) (new : k∉w.cs)
    (e : Nat × Nat) (p : Nat → Lex P) :
    Topology (w.attach k (area a c t) e p) := by
  let W := w.attach k (area a c t) e p
  have now : W.sets k = area a c t := ite_eq_left rfl
  have prior (i : Nat) (mi : i∈w.cs) : W.sets i=w.sets i := (Books.atOld new mi).2.1
  have decideOld (i : Nat) (mi : i∈w.cs) :
      Below W.sets i k ∨ ∀ x, W.sets i x=true → W.sets k x=false := by
    unfold Below
    rw [prior i mi,now]
    by_cases take : ∃ x, w.sets i x=true ∧ area a c t x=true
    · obtain ⟨x,z,h⟩ := take
      exact Or.inl (fun j y => (areaOld fr (loc.scope i mi _ y)
        (loc.scope i mi _ z) (loc.block i mi _ _ y z)).trans h)
    exact Or.inr (fun j y => Bool.eq_false_iff.mpr (fun h => take ⟨j,y,h⟩))
  refine ⟨?_,?_⟩
  · intro i mi j mj
    change i∈k::w.cs at mi
    change j∈k::w.cs at mj
    rcases List.mem_cons.mp mi with ei|oldI
    · subst i
      rcases List.mem_cons.mp mj with ej|oldJ
      · subst j
        exact Or.inl (fun _ x => x)
      rcases decideOld j oldJ with inc|no
      · exact Or.inr (Or.inl inc)
      exact Or.inr (Or.inr (fun x h => Bool.eq_false_iff.mpr
          (fun on => Bool.false_ne_true ((no x on).symm.trans h))))
    rcases List.mem_cons.mp mj with ej|oldJ
    · subst j
      exact (decideOld i oldI).imp_right Or.inr
    change Below W.sets i j ∨ Below W.sets j i ∨ ∀ x, W.sets i x=true → W.sets j x=false
    unfold Below
    rw [prior i oldI,prior j oldJ]
    exact top.lam _ oldI _ oldJ
  change (k::w.cs).reverse.Pairwise (fun i j => ¬Below W.sets j i)
  rw [List.reverse_cons]
  refine List.pairwise_append.mpr ⟨?_,by simp,?_⟩
  · apply List.Pairwise.imp_of_mem _ top.order
    intro i j mi mj h
    unfold Below
    rw [prior _ (List.mem_reverse.mp mj),prior _ (List.mem_reverse.mp mi)]
    exact h
  intro i mi j mj q
  obtain rfl := List.mem_singleton.mp mj
  have prev := List.mem_reverse.mp mi
  have hit := q t (by rw [now];exact atTip _ _ _)
  rw [prior i prev] at hit
  exact fr.1 (loc.scope _ prev _ hit)

variable [IntModule P]

theorem folder (loc : Local a w.sets w.cs) (fr : a.shelf.Fresh (a.tag c t b)) :
    Topology (w.folder a c t b) := by
  unfold Books.folder
  dsimp only
  split
  · exact ⟨top.lam,top.order⟩
  exact top.attach loc fr (fun m => Nat.lt_irrefl _ (Desk.spareGt m)) _ _

theorem respond (loc : Local a w.sets w.cs) (fr : a.shelf.Fresh (a.tag c t b))
    (r : Desk.Response) : Topology (w.respond a c t b r) := by
  cases r with
  | fuse => exact top.folder loc fr
  | _ => exact top

#print axioms attach
#print axioms folder
#print axioms respond
end Topology
end PortChart.Exit
