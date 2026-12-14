import SinglePortProgram
import RebuildSupport

/-! Local execution at the real v0.3 post-pivot chart, including BT1
with updated coefficients, full physical axis support, BT2 and DF1–3.
No intermediate matrix tables, endpoint witnesses, price choices, or
postconditions are supplied by the program. -/
namespace SinglePortExecution
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision ParityLayout
  ParityPeelPass ParitySource ParityInvariantPost ParityInvariantPrice
  ParityUnperturb ParityInvariantCarry ParityConnectGate
  SinglePortOldSlots SinglePortLines SinglePortInterior SinglePortReady
  SinglePortFootprint SinglePortState SinglePortProgram RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildHistory RebuildFamily
  RebuildChildren RebuildVirtual RebuildScan RebuildStart RebuildGateGeometry
  RebuildGateMove RebuildMachine RebuildProgram RebuildRep RebuildSupport
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat}
  [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {π : Forget Q P}

variable (tr : ParityInvariant.Trace u sc π z) (w : Follow u sc π z)

theorem dummyAxes :
    D (state tr w).w = z.D ++ T z ∧ E (state tr w).w = z.E ++ C' z := by
  have eq : (keys z).map (pairAt z) = ParityGateSum.wires (gates z) := by
    rw [←allGates,ParityGateSum.wires,List.map_map]; rfl
  change dr ((keys z).map (pairAt z)) = _ ∧ dc ((keys z).map (pairAt z)) = _
  rw [eq]
  have d : dr (ParityGateSum.wires (gates z)) = (gates z).map Gate.row := by
    rw [dr,ParityGateSum.wires,List.map_map]; rfl
  have e : dc (ParityGateSum.wires (gates z)) = (gates z).map Gate.col := by
    rw [dc,ParityGateSum.wires,List.map_map]; rfl
  rw [d,e,gates,List.map_append,List.map_append,z.slots.rows,z.slots.cols]
  exact ⟨rfl,rfl⟩

theorem beginRep : BT1 (state tr w) (ParityPad.matrix u) u.rows B' z.N' w.fit := by
  refine ⟨(summary w.ledger).1,?_⟩
  rw [(dummyAxes tr w).1,(dummyAxes tr w).2]
  exact w.represent

theorem beginAxis : Axis (state tr w) B' z.N' := by
  intro i j nz
  unfold Pair
  rw [(dummyAxes tr w).1,(dummyAxes tr w).2]
  exact w.support _ _ nz

theorem linePrices {s : State F Q} {es : List (Op Q)} (run : Run (state tr w) es s) :
    ∀ e ∈ lines u, π.map (amount B' s.p.a e) = target u sc e := by
  have same := (RebuildRep.history run (beginRep tr w)).2
  intro e h
  have x := same _ (ParityTight.ends_iff.mpr ⟨e,h,.inl rfl⟩)
  have y := same _ (ParityTight.ends_iff.mpr ⟨e,h,.inr rfl⟩)
  unfold amount ParityPivotDual.col
  rw [x,y]
  exact w.df1 _ h

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  [DecidableLE Q]

theorem executes (qsc : Scalars Q) (tr : ParityInvariant.Trace u sc π z)
    (base : Basis (ParityPad.matrix u) u.rows B) (prior : Prior z g)
    (sourceFree : ∀ J ∈ z.new, Normal z J)
    (routes : ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ L, Route z g J v L)
    (openLine : Occupied z) :
    ∃ w : Follow u sc π z,
      let s := state tr w
      Basis (ParityPad.matrix u) u.rows B' ∧
      (∀ H ∈ z.new, ∃ i j, scan qsc s H blank blank = .encounter i j ∧
        Conflict s H blank blank i j ∧ (i = tip s.w H ∨ j = tip s.w H)) ∧
      ∀ p : Program qsc s z.new,
        let b := p.finish
        Active b p.queue ∧
        BT1 b (ParityPad.matrix u) u.rows B' z.N' (coeff p w.fit) ∧
        Axis b B' z.N' ∧
        (∀ e ∈ lines u, π.map (amount B' b.p.a e) = target u sc e) ∧
        ∀ H ∈ p.queue,
          (∀ v ∈ ends b.w.G, b.w.S H v = true →
            ∃ X Y, Live b H v X Y ∧
              RebuildMove.cost b.w (localKeys b.w b.cs H) (X++Y) b.p = 0) ∧
          (0 < b.p.q H → ∀ a σ, Bare b.w (children b.w H) a →
            Sound b H a σ (scan qsc b H a σ)) := by
  obtain ⟨w,initial,first,all⟩ := nextProgram qsc tr base prior sourceFree routes openLine
  refine ⟨w,w.basis,first,?_⟩
  intro p
  obtain ⟨h,r,after⟩ := all p
  exact ⟨h,finalRep p initial (beginRep tr w),finalAxis p (beginAxis tr w),
    linePrices tr w r,after⟩

#print axioms dummyAxes
#print axioms beginRep
#print axioms beginAxis
#print axioms linePrices
#print axioms executes

end SinglePortExecution
