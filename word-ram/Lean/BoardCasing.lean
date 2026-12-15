import BoardLatch
/-!
At zero price the auxiliary all-idle split desk can be shaded before
the forced clip. This transfer changes neither the itinerary itself
nor the clip test, and can only shrink the idle quota.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable BoardWalk
  ParitySenderTrack ParityGrowthFork ParityUnits
variable {F P : Type} {z : Log F P} {q : Tiles} {pool names : Nat→Roster}
  {x y r p level t d e : Nat} {xs : Legs}

def shade (z : Log F P) (names : Nat→Roster) := z.rebind (z.desk.dim names)

theorem shadedWaiting : (z.shade names).desk.waiting ⊆ z.desk.waiting := by
  intro k hk
  obtain ⟨i,mi,role,addr⟩ := Desk.waitingEq.mp hk
  exact Desk.waitingEq.mpr ⟨i,mi,(Desk.dimIdle.mp role).1,addr⟩

theorem Booked.shade (v : z.Booked q pool r level x y) :
    (z.shade names).Booked q pool r level x y := by
  refine ⟨v.address,v.input,v.parent,v.rank,Desk.dimPlus.mpr v.exit,?_⟩
  intro i eq
  obtain ⟨send,site,away⟩ := v.states _ eq
  exact ⟨Desk.dimPlus.trans send,site,
    fun idle=>away (Desk.dimIdle.mp idle).1⟩

theorem Packed.shade (v : z.Packed q pool r level xs) :
    (z.shade names).Packed q pool r level xs := by
  induction xs generalizing r level with
  | nil => trivial
  | cons i ys ih =>
    obtain ⟨x,y⟩ := i
    exact ⟨v.1.shade,ih v.2⟩

section
variable [Field F] [IntModule P] [LE P] {sc : Scalars P}
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
theorem tintedFork {arc : Nat→Nat→Prop} (rt : Route (Driven q pool) arc e p xs)
    (placed : z.Packed q pool r level xs)
    (lead : z.desk.s.g.role r=.plus) (apart : ParityGuard.Outside z.desk.s.g r p)
    (v : (z.shade names).desk.Unsealed sc) :
    Fork v.family r p (conduit r xs) :=
  branch (.last (Desk.dimPlus.mpr lead)) (Packed.arm rt placed.shade v.family rfl) rfl apart (by simp)

end
theorem closedStem : z.desk.s.before (conduit r xs)=some r := by
  simp [Book.before,conduit,Cutout.parent]

#print axioms shadedWaiting
#print axioms tintedFork
#print axioms closedStem
end BoardCalendar.Log
