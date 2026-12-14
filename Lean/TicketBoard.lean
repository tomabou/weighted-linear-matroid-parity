import TicketCuts
import TicketLocal
import OldGate
import RoutePlan

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
At a cross-root meeting, a previously allocated gate is either retained
or retired, depending on the actual path. A touched positive cut has
a new private pair of names, including when it used to have a gate.
-/
namespace TicketBoard
open Lean.Grind ParityCode ParityExplore ParitySenderCuts ParitySenderPair
  ParitySenderTrack ParityBud ParityBare ParityPeelPass RoutePlan TicketAtlas
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  (w : Packet.Ticket u sc)

def old (i j : Nat) :=
  if i = ImmData.child w.z ∨ j = ImmData.child w.z then [] else [OldGate.key w]

def gate (i j : Nat) :=
  if i = ImmData.child w.z ∨ j = ImmData.child w.z then FreshGate.door (axis w.p) w.p.dual.S
  else OldGate.gate w

theorem active : OldGate.key w ∈ w.p.dual.cs := by
  rw [w.hit.cuts]
  exact List.mem_cons_self

variable {i j : Nat} (f : meet w.p = some (i,j))
include f

theorem names :
    let ks := visited w.p (path w.p.atlas i j)
    ks.map (gate w i j) = ks.map (FreshGate.door (axis w.p) w.p.dual.S) := by
  dsimp only [gate]
  split
  · rfl
  next n =>
    apply OldGate.map
    intro h
    have touched := _root_.of_decide_eq_true (List.mem_filter.mp h).2
    exact touched.2 (TicketCuts.untouched w f n)

variable (diff : root w.p.units i ≠ root w.p.units j)
include diff

theorem slots :
    let L := path w.p.atlas i j
    Slots (RouteDual.dual (TicketLocal.same w) (rows w.p L) (cols w.p L))
      (swap w.p.B w.p.N L) (swap w.p.N w.p.B L) (stay w.p.B L)
      (take w.p.B L) (take w.p.N L) (gate w i j) (old w i j) (visited w.p L) := by
  let L := path w.p.atlas i j
  let ks := visited w.p L
  have nd : ks.Nodup := (TicketLedger.nd w).filter _
  have sub : ks ⊆ w.p.dual.cs := fun _ hk => (List.mem_filter.mp hk).1
  have back : old w i j ⊆ w.p.dual.cs := by
    intro k hk
    unfold old at hk
    split at hk
    · contradiction
    rw [List.mem_singleton.mp hk]
    exact active w
  have cut (k : Nat) (hk : k ∈ w.p.dual.cs) :
      pop (s w k) ((take w.p.B L ++ r w.p L) ++ (take w.p.N L ++ c w.p L)) =
        pop (w.p.dual.S k) L := by
    rw [←ParityBud.pop_perm _ (partition w.hit.valid f diff)]
    exact RouteDual.count (TicketLocal.same w) (onAxis w.hit.valid f diff) hk
  obtain ⟨left,right,_⟩ := TicketSplit.stays w f
  refine ⟨RoutePlan.labels (TicketSplit.balance w f) ?_,?_,?_,FreshGate.lam (TicketCuts.disjoint w),
    ?_,?_,FreshGate.newOrder _ _ nd,?_,?_,?_,?_⟩
  · rw [names w f]
    exact FreshGate.nd _ w.hit.valid.nd nd
  · unfold d
    rw [left]
    unfold old gate
    split
    · rfl
    exact OldGate.rows w
  · unfold e
    rw [right]
    unfold old gate
    split
    · rfl
    exact OldGate.cols w
  · intro k m
    have hk := (List.mem_append.mp m).elim (fun a => back a) (fun a => sub a)
    unfold gate
    split
    · exact FreshGate.ports _ _ hk
    exact OldGate.ports w k hk
  · unfold old
    split <;> simp
  · intro k m
    refine (cut k (back m)).trans ?_
    unfold old at m
    split at m
    · contradiction
    next h =>
      rw [List.mem_singleton.mp m]
      exact TicketCuts.untouched w f h
  · intro k
    change k ∈ ks ↔ k ∈ w.p.dual.cs ∧ 0 < w.p.dual.q k ∧
      pop (s w k) ((take w.p.B L ++ r w.p L) ++ (take w.p.N L ++ c w.p L)) ≠ 0
    by_cases hk : k ∈ w.p.dual.cs
    · rw [cut k hk]
      simp only [ks,visited,List.mem_filter,decide_eq_true_eq]
      grind
    exact ⟨fun m => False.elim (hk (sub m)),fun m => False.elim (hk m.1)⟩
  · intro k m
    unfold old at m
    unfold gate
    split
    next h => simp [h] at m
    next h =>
      rw [if_neg h] at m
      rw [List.mem_singleton.mp m]
      exact OldGate.secure w
  · intro k m
    unfold old at m
    unfold gate
    split
    next h => simp [h] at m
    next h =>
      rw [if_neg h] at m
      rw [List.mem_singleton.mp m]
      exact OldGate.df3 w

#print axioms active
#print axioms names
#print axioms slots
end TicketBoard
