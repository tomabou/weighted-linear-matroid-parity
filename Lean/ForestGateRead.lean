import ForestBasis

/-! Executable gate synthesis. A malformed ticket has a total
fallback gate. Every certified packet is shown to pass the tests
for both gate fields, including off-axis coordinates. -/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
  ParityPriceMotion ParityConnectGate ParityPeelPass ParitySenderTrack ParitySenderPair
variable {F P : Type} {u : Input F P}
  [IntModule P] [DecidableEq P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]

namespace Executable

def assemble (r c : Nat) (d : Bool) (m : Nat → Bool) : Gate Nat :=
  if h : m r = true ∧ m c = false then ⟨r,c,d,m,h.1,h.2⟩ else ParityBare.door 1 0

theorem assembled (g : Gate Nat) : assemble g.row g.col g.tipRow g.mark = g := by
  rw [assemble,dite_eq_left ⟨g.mr,g.mc⟩]

namespace Ticket
variable (e : Ticket F P) (u : Input F P)

def old (i j : Nat) :=
  if tip u ∈ e.itinerary u i j then []
  else if (select u e.z).parent.isSome then [slot u] else []

def fresh (i j : Nat) :=
  let L := e.itinerary u i j
  (cuts u e.t ++ [slot u]).filter (fun k =>
    decide (¬ e.b.state.p k ≤ 0 ∧ pop ((select u e.z).zonesExec u k) L ≠ 0))

def gate (i j k : Nat) :=
  let c := select u e.z
  if k ∈ e.old u i j then
    let g := Post.pack e.t u (c.parent.getD 0)
    let mask := c.zonesExec u (slot u)
    let d := decide (c.parent.getD 0 ∈ e.t.B)
    assemble g.1 g.2 d (if d then mask else fun x => !mask x)
  else assemble (newTip u k) (newBud u k) true (c.zonesExec u k)

def keys :=
  let c := select u e.z
  slot u :: ((cuts u e.t).filter (fun i => !c.uses i) ++ (cuts u e.t).filter c.uses)
end Ticket
#print axioms assembled
end Executable

namespace Executive.Packet
variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (a : Packet u sc) {i j : Nat} (f : meet a.p = some (i,j))

open Classical in
theorem readKeys : a.raw.keys u = a.q.cs := by
  let c := select u a.raw.z
  have A : (fun i => !c.uses i) = (fun i => decide (¬ a.q.lines i)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq]
    exact not_congr (a.q.uses a.read)
  have B : c.uses = (fun i => !(decide (¬ a.q.lines i))) := by
    funext i
    have eq : (!c.uses i) = decide (¬ a.q.lines i) := congrFun A i
    rw [←eq,Bool.not_not]
  change slot u :: ((cuts u a.raw.t).filter (fun i => !c.uses i) ++
    (cuts u a.raw.t).filter c.uses) = _
  rw [A,B,Post.cs,a.q.starts,List.cons_append]
  rfl

include f
theorem readOld : a.raw.old u i j = a.oldKeys i j := by
  rw [Ticket.old,oldKeys,a.itineraryRead f,a.read.parent]
  cases p : a.q.parent <;> simp [Post.ds,p]

theorem readFresh : a.raw.fresh u i j = a.newKeys i j := by
  rw [Ticket.fresh,newKeys,a.itineraryRead f,a.q.zoneRead a.read]
  rfl

theorem readGate : a.raw.gate u i j = a.gate i j := by
  funext k
  simp only [Ticket.gate,a.readOld f,a.read.parent,a.q.zoneRead a.read,gate]
  by_cases m : k ∈ a.oldKeys i j
  · rw [ite_eq_left m,dite_eq_left m]
    have h := assembled (a.q.oldGate (a.oldKey.mp m).2.1)
    simpa only [Post.oldGate,Post.pairAt,decide_eq_true_eq,↓reduceIte] using h
  rw [ite_eq_right m,dite_eq_right m]
  exact assembled (a.q.newGate k)

#print axioms readKeys
#print axioms readOld
#print axioms readFresh
#print axioms readGate
end Executive.Packet

end ForestLine
