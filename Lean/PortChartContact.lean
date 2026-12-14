import PortChartRackRelay

/-!
# Signed contact interface

At an augmenting collision it is immaterial whether unused normal
blocks point forward, backward, or are still asleep. This interface
forgets the traversal that found the collision, while retaining the
actual table, graph and physical active cuts.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR ParityBRUnique ParitySenderCuts
variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  {z : Frontline F P} {v : Books P} {n m l : Nat}


variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}

structure Harvest.Present (sc : Scalars P) (u : Input F P) (s : Frontline F P)
    (w : Books P) : Prop where
  base : Station sc u s w
  free : Free u s.desk s.mark
  even : u.m%2=0

structure Harvest.Contact (sc : Scalars P) (u : Input F P) (h : Harvest F P) : Prop where
  phase : Harvest.Present sc u h.front h.ledger
  cards : Cards u h.front h.ledger h.diary
  paid : h.ledger.paidAll
  collision : h.front.desk.meet=some (h.v,h.z)
  distinct : h.front.desk.ancestorAt h.v≠h.front.desk.ancestorAt h.z
  roots : Roots sc u h.front

theorem Harvest.Contact.exact (a : h.Contact sc u) :
    Basis (normalized u) u.rows h.board.B' ∧
      defect h.board.B (graph u) = defect h.board.B' (graph u) + 2 ∧
      h.walk.Perm (h.board.X++h.board.Y) ∧ (h.board.X++h.board.Y).Nodup ∧ h.board.X ≠ [] ∧
      ParityNonzero.Only h.board.M h.board.X h.board.Y h.board.matching :=
  a.cards.verified a.phase.base.escrow a.phase.base.armed.ready a.collision a.distinct

theorem Harvest.Contact.after (a : h.Contact sc u) :
    let b := h.board
    ParityRound.Output
      (a.phase.base.escrow.nextDual a.phase.base.armed.ready.live.sparse h.walk)
      (normalized u) u.rows b.M b.B b.N b.B' b.N' b.D b.E b.U b.W b.R b.Z b.oldGates b.newGates :=
  a.cards.after a.phase.base.escrow a.phase.base.armed.ready a.collision a.distinct


variable {e : Nat×Nat}
omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] [Std.IsLinearOrder P] [DecidableEq P] in
theorem Harvest.Present.speaking (r : Harvest.Present sc u s w) (me : e∈graph u)
    (one : single s.desk.shelf.B e=true) (i : Nat) (mi : i=e.1 ∨ i=e.2) :
    s.desk.s.g.role i=.plus := by
  have m := r.base.escrow.sourceRole r.base.armed.ready.table r.base.armed.ready.side
    r.base.plain r.free me one
  rcases mi with rfl|rfl
  · exact m.1
  exact m.2.1

omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] [Std.IsLinearOrder P] [DecidableEq P] in
theorem Harvest.Present.mute (a : Harvest.Present sc u s w) (me : e∈graph u)
    (one : single s.desk.shelf.B e=true) : Mute s.desk.shelf.M e.2 := by
  let q := a.base
  have ne := (q.escrow.single_iff q.armed.ready.table q.armed.ready.side me).mp one
  have h := q.plain.align _ me (a.free _ me one)
  have no := (h.resolve_left (fun z=>ne z.1)).2.2.2.2
  exact fun j=>⟨Classical.byContradiction (fun nz=>no j (.inl nz)),
    Classical.byContradiction (fun nz=>no j (.inr nz))⟩

omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] [Std.IsLinearOrder P] [DecidableEq P] in
theorem Harvest.Present.preserved (a : Harvest.Present sc u s w) (me : e∈graph u)
    (one : single s.desk.shelf.B e=true) (mi : i=e.1 ∨ i=e.2) :
    s.desk.s.g.h i=w.p i := by
  have rate:=a.base.escrow.ledger.prices _ (a.base.armed.ready.live.book.candidate
    (a.speaking me one i mi))
  have off : s.mark (s.desk.s.g.block i)=none := by
    rcases mi with rfl|rfl
    · exact a.free _ me one
    rw [←a.base.escrow.whole _ me];exact a.free _ me one
  have no : ∀ k∈w.cs,w.sets k i=false :=
    fun _ m=>a.base.ports.unmarked a.base.escrow.toNetwork off m
  have z : ParityShieldPort.depth w.sets w.q w.cs i=0 := by
    generalize w.cs=ks at no ⊢
    induction ks with
    | nil=>rfl
    | cons k ks ih=>
      rw [ParityShieldPort.depth,no k List.mem_cons_self,ite_eq_right Bool.false_ne_true,
        ih (fun _ m=>no _ (List.mem_cons_of_mem _ m))]
      grind
  rw [rate,ParityProgressWitness.height,z]
  grind


theorem Harvest.Sound.contact (a : h.Sound sc u s w) (base : OpenPhase sc u s w)
    (first : Roots sc u s) : h.Contact sc u := by
  obtain ⟨_,_,_,trail,_⟩ := a.measure
  exact ⟨⟨a.phase.base,a.phase.free,a.phase.even⟩,a.cards,a.paid,a.collision,a.distinct,trail.roots base first⟩

#print axioms Harvest.Contact.exact
#print axioms Harvest.Contact.after
#print axioms Harvest.Present.speaking
#print axioms Harvest.Present.mute
#print axioms Harvest.Present.preserved
#print axioms Harvest.Sound.contact
end PortChart.Exit
