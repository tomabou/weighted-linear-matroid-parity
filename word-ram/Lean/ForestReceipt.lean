import ForestContacts
import ForestExchangeCuts
import ForestObserver

/-! Rebase the heuristic-free local digit witness to the old gate
of the actual allocated board. Extension only changed coordinates
above the highest existing slot. This supplies all three Trace fields
for a second encounter across distinct roots. -/
namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParityExplore ParitySenderTrack ParitySenderPair
  ParityInvariantPort ParityShieldPort ParityPriceMotion
  ParityInvariant ParityDefect ParityPad ParityBridge ParityCollision ParityBare
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {i j l x : Nat}

theorem age (m : x/2 ≤ slot u) (ls : List Nat) :
    depth k.q.zones k.raw.b.state.p ls x = depth k.q.area k.raw.b.state.p ls x := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => rw [depth,depth,k.q.zoneOld m,ih]

theorem outsideAge : depth k.q.zones k.raw.b.state.p k.q.cs (ForestLine.bud u) = 0 := by
  rw [k.age (by unfold ForestLine.bud tip slot; omega)]
  apply ParityProgressStep.empty_depth
  intro l m inside
  apply False.elim
  apply k.q.budOff
  rcases k.q.every.mp m with rfl|old
  · exact .inl (k.q.inSlot.mp inside)
  rw [k.q.oldZone old,S,decide_eq_true_eq] at inside
  exact .inr (inside.symm ▸ old)

variable (f : meet k.p = some (i,j)) (diff : root k.p.units i ≠ root k.p.units j)
include f diff

theorem readHeight (m : l ∈ k.oldKeys i j) (mx : x/2 ≤ slot u) :
    ParityInvariantPort.read (k.exchange f diff) l (Observer.observe sc) x =
      Observer.observe sc (k.raw.b.state.h x) := by
  change Observer.observe sc (k.raw.b.state.a x - depth k.q.zones k.raw.b.state.p k.q.cs x +
    depth k.q.zones k.raw.b.state.p k.q.cs (ParityShieldPort.bud (k.gate i j l))) = _
  rw [(k.coordinates m).1,k.outsideAge,AddCommMonoid.add_zero,k.age mx,
    ←ParityProgressWitness.height,k.col.chronicle.market.height]

theorem retainedChart (m : l ∈ (k.exchange f diff).old) :
    Nonempty (Chart (k.exchange f diff) l) := by
  have mem : l ∈ k.oldKeys i j := m
  let p := Post.box k.q.node (ForestLine.bud u) k.q.notLiveBud 0
  refine ⟨Observer.observe sc,Observer.cancels sc,p,fun _ e => k.covered f diff m e,?_⟩
  intro y hy
  have live := k.covered f diff m hy
  have np := (k.oldKey.mp mem).2.1
  have ne : y ≠ ForestLine.bud u := fun e => k.q.notLiveBud (e ▸ live)
  have pay := Observer.relative k.read k.col np live
  have me := (k.q.reached _ ((k.q.exactLive _).mp live).1).1
  have bd : ParityShieldPort.bud ((k.exchange f diff).gate l) = ForestLine.bud u :=
    (k.coordinates mem).1
  rw [bd,k.readHeight f diff mem (by unfold ForestLine.bud tip slot; omega),
    k.readHeight f diff mem (Nat.le_of_lt (List.mem_range.mp me))]
  simpa [p,Post.box,ne] using pay

theorem archive : Trace u sc (drop P) (k.exchange f diff) :=
  ⟨k.receipt f diff,k.exchangeShape f diff,fun _ m => k.retainedChart f diff m⟩

theorem updates :
    let B := swap k.p.B k.p.N (path k.p.atlas i j)
    let z := k.exchange f diff
    After z ∧ Carried z ∧ Basis (matrix u) u.rows B ∧
    defect k.p.B (lines u) = defect B (lines u) + 2 ∧
    Nonempty (ParityInvariantCarry.Follow u sc (drop P) z) := by
  have b : Basis (matrix u) u.rows k.p.B := k.cert.pending.1.basis
  have a := update (k.exchange f diff) b
  have t := k.archive f diff
  exact ⟨a.1,preserve _ b (guarded t),a.1.1,a.2.2,ParityInvariantCarry.next t b⟩

#print axioms age
#print axioms outsideAge
#print axioms readHeight
#print axioms retainedChart
#print axioms archive
#print axioms updates

end ForestLine.Executive.Packet
