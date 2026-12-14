import SinglePortExecution
import LocalDriver

/-! Executable local search, zero-child restarts and payment, from
the post-pivot chart up to the first local collision or parent exhaustion.
Unlike a preservation theorem for supplied programs, this theorem has
no program, signs, gates-to-retire, or payment choices as parameters. -/
namespace SinglePortDriver
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision ParityLayout
  ParityPeelPass ParitySource ParityInvariantPost ParityInvariantPrice
  ParityUnperturb ParityInvariantCarry ParityConnectGate
  SinglePortOldSlots SinglePortLines SinglePortInterior SinglePortReady
  SinglePortFootprint SinglePortState SinglePortProgram SinglePortExecution RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildHistory RebuildFamily
  RebuildChildren RebuildVirtual RebuildScan RebuildStart RebuildGateGeometry
  RebuildGateMove RebuildMachine RebuildProgram RebuildRep RebuildSupport
  LocalMarks LocalDiscover LocalGrowth LocalProgram LocalDriver

variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat} {H : Nat} {rs : List Nat}
  [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {π : Forget Q P}

variable (tr : ParityInvariant.Trace u sc π z) (w : Follow u sc π z)

theorem ready (a : Active (state tr w) z.new) (q : z.new = H :: rs) :
    Work (state tr w) z.new H empty := by
  have head : H ∈ z.new := by rw [q]; exact List.mem_cons_self
  refine ⟨a,SinglePortLines.numbered u,head,?_,((z.slots.select H).mp head).2.1,initial _ _⟩
  intro J m
  have l := laminar a.toHealthy H (a.pending H head).1 J (a.pending J m).1
  have ord := z.slots.newOrder
  rw [q] at m ord
  rcases List.mem_cons.mp m with rfl|tail
  · exact .inl (fun _ i => i)
  exact l.imp_right (fun t => t.resolve_left ((List.pairwise_cons.mp ord).1 J tail))

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] [DecidableLE Q]

def entry (qsc : Scalars Q) (a : Active (state tr w) z.new) (q : z.new = H :: rs) :
    Result qsc (state tr w) z.new H :=
  LocalDriver.run qsc (ready tr w a q)
    (List.nodup_append.mp (ParityInvariantCuts.unique z)).2.1

theorem next (qsc : Scalars Q) (tr : ParityInvariant.Trace u sc π z)
    (base : Basis (ParityPad.matrix u) u.rows B) (prior : Prior z g)
    (sourceFree : ∀ J ∈ z.new, Normal z J)
    (routes : ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ L, Route z g J v L)
    (openLine : Occupied z) (q : z.new = H :: rs) :
    ∃ w : Follow u sc π z, ∃ a : Active (state tr w) z.new,
      let p := (entry tr w qsc a q).program
      let b := p.finish
      Basis (ParityPad.matrix u) u.rows B' ∧
      Terminated b p.queue H ∧
      Active b p.queue ∧
      BT1 b (ParityPad.matrix u) u.rows B' z.N' (coeff p w.fit) ∧
      Axis b B' z.N' ∧
      (∀ e ∈ lines u, π.map (amount B' b.p.a e) = target u sc e) ∧
      ∀ J ∈ p.queue,
        (∀ v ∈ ends b.w.G, b.w.S J v = true →
          ∃ X Y, Live b J v X Y ∧
            RebuildMove.cost b.w (localKeys b.w b.cs J) (X++Y) b.p = 0) ∧
        (0 < b.p.q J → ∀ f σ, Bare b.w (children b.w J) f →
          Sound b J f σ (scan qsc b J f σ)) := by
  obtain ⟨w,a,_,all⟩ := nextProgram qsc tr base prior sourceFree routes openLine
  let r := entry tr w qsc a q
  obtain ⟨active,run,after⟩ := all r.program
  exact ⟨w,a,w.basis,terminated qsc r,active,finalRep r.program a (beginRep tr w),
    finalAxis r.program (beginAxis tr w),linePrices tr w run,after⟩

#print axioms ready
#print axioms next

end SinglePortDriver
