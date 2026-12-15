import ForestOrdinaryCards

/-! Load the compressed center as well as every exterior line.
All signs, heights and array entries are those of the executed
program. Neither its old edit certificate nor its price reader
is assumed to store the signs of the merged block. -/
namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestLine.Executable ParityRoute ParityPriceRead ParityExplore
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {x i j : Nat}

theorem nodeName (i : Nat) :
    k.q.node.live i ↔ k.directory.At (slot u) i := by
  have ch := k.col.chronicle
  constructor
  · intro on
    exact ⟨(k.landed.send i).mpr (ch.market.pattern.keep i (.inl on)),
      Post.insideBlock k.read ((k.q.exactLive i).mp on).1⟩
  rintro ⟨sx,b⟩
  have m := (k.landed.send i).mp sx
  have mem := (ch.market.pattern.axes _ m).1
  apply ch.liveAt m
  apply Classical.byContradiction
  intro out
  exact Post.realId mem ((Post.outsideBlock k.read mem out).symm.trans b)

theorem corePrev :
    k.directory.prev (slot u) = k.q.parent.map ForestLine.axis :=
  parentAt.trans k.read.parent

theorem nodeCharge : k.q.node.Price sc k.directory.g.h
    (k.directory.input (k.directory.prev (slot u))) := by
  intro x live
  have ch := k.col.chronicle
  have ret := ch.retained (x:=x) (.inl live)
  have price := k.q.price x live
  rw [k.corePrev]
  cases pr : k.q.parent with
  | none =>
    rw [pr,Edit.base] at price
    change Enc sc (k.raw.b.state.h x - -(k.raw.b.state.time + k.raw.z.time)) _
    rw [show k.raw.b.state.h x - -(k.raw.b.state.time + k.raw.z.time) =
      k.raw.z.h x + k.raw.z.time by grind]
    exact Post.shiftedPrice price
  | some r =>
    rw [pr,Edit.base] at price
    have rr := ch.retained (x:=r.val) (.inr r.property)
    change Enc sc (k.raw.b.state.h x - k.raw.b.state.h r.val) _
    rw [show k.raw.b.state.h x - k.raw.b.state.h r.val =
      k.raw.z.h x - k.raw.z.h r.val by grind]
    exact price

theorem centerEntry (on : k.directory.At (slot u) x) : k.directory.Card sc (slot u) := by
  apply k.eligible.fill (n:=k.q.node) on _ k.nodeName k.nodeCharge
  · intro v
    apply Post.certifySigns k.read.chosen.ready
    intro h
    rw [k.corePrev,h] at v
    contradiction
  intro i live
  exact ite_eq_left ((Post.usesEq k.read _).mpr live)

theorem catalogue : k.directory.Catalogue sc := by
  refine ⟨?_,fun _ _ sx p => k.indexParent sx p⟩
  intro x sx
  have m := (k.col.chronicle.market.pattern.axes _ ((k.landed.send _).mp sx)).1
  by_cases inc : k.q.lines (x/2)
  · have e : k.directory.g.block x = slot u := Post.insideBlock k.read inc
    rw [e]
    exact k.centerEntry ⟨sx,e⟩
  have e : k.directory.g.block x = x/2 := Post.outsideBlock k.read m inc
  rw [e]
  exact k.outerCard ⟨sx,e⟩ inc

#print axioms nodeName
#print axioms corePrev
#print axioms nodeCharge
#print axioms centerEntry
#print axioms catalogue

end ForestLine.Executive.Packet
