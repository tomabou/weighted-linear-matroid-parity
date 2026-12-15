import SinglePortForestDriver
/-! The missing pre-exchange invariant, independent of the representation
of source or ordinary cuts. No assertion about postpivot entries, dual
feasibility, tightness, determinants or output labels is assumed. -/
namespace BoardOrigin
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision ParityLayout
  ParityPeelPass ParitySource ParityInvariantPost ParityInvariantPrice
  ParityUnperturb ParityInvariantCarry ParityConnectGate
  ParityInvariantRequest ParityInvariantWitness
  SinglePortOldSlots SinglePortLines SinglePortInterior SinglePortReady
  SinglePortFootprint SinglePortState SinglePortProgram SinglePortExecution
  RebuildGeometry RebuildMove RebuildPrices RebuildLive RebuildHistory RebuildFamily
  RebuildChildren RebuildVirtual RebuildScan RebuildStart RebuildGateGeometry
  RebuildGateMove RebuildMachine RebuildProgram RebuildRep RebuildSupport
  LocalMarks LocalDiscover LocalGrowth LocalProgram LocalDriver

variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat} {H J : Nat} {rs L X Y V₀ V₁ : List Nat}

def Pattern (z : Collision u B B' Q) (J : Nat) (v : Endpt (Line z J)) (vs : List Nat) :=
  let X := diff (mask vs ∘ orig) (SinglePortLines.path z J)
  X v = false ∧ X (other v) = true ∧ ∀ j, j ≠ v.1 → full X j

structure Scope (z : Collision u B B' Q) : Prop where
  occupied : Occupied z
  covered : ∀ J ∈ z.new, ∀ k ∈ z.dual.cs, z.dual.q k ≠ 0 →
    k ≠ J → Below z.dual.S k J → k ∈ keys z
  prior : ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ V₀ V₁,
    Interior z J V₀ V₁ ∧ Pattern z J v (V₀++V₁)

theorem normalPattern {v : Endpt (Line z J)} (a : Prior z g) (r : Route z g J v L)
    (n : Normal z J) (ap : ParityDefect.AP1 B (z.R++z.Z) (lines u))
    (perm : (V₀++V₁).Perm (padded g v L)) : Pattern z J v (V₀++V₁) := by
  have t : mask (V₀++V₁) = mask (padded g v L) := by
    funext i; simp [mask,perm.mem_iff]
  unfold Pattern
  rw [t]
  exact ParityInvariantWitness.formula (SinglePortReady.formula a r n ap)

theorem acquired {v : Endpt (Line z J)} (m : Moved z J V₀ V₁ X Y)
    (c : ParityInvariantCuts.Shape z) (hj : J ∈ z.new) (p : Pattern z J v (V₀++V₁)) :
    orig v ∉ X++Y ∧ orig (other v) ∈ X++Y ∧
      ∀ j, j ≠ v.1 → full (mask (X++Y) ∘ orig) j := by
  have eq : diff (mask (V₀++V₁) ∘ orig) (SinglePortLines.path z J) = mask (X++Y) ∘ orig := by
    funext x
    have h := m (orig x)
    rw [internal c hj x] at h
    by_cases a : orig x ∈ V₀++V₁ <;> by_cases b : orig x ∈ pivot z <;>
      simp [mask,diff,SinglePortLines.path,a,b,h]
  unfold Pattern at p
  rw [eq] at p
  exact ⟨by simpa [mask] using p.1,by simpa [mask] using p.2.1,p.2.2⟩

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {π : Forget Q P}
  (tr : ParityInvariant.Trace u sc π z) (w : Follow u sc π z)

theorem activation (a : Scope z) : Active (state tr w) z.new := by
  refine ⟨⟨SinglePortState.valid tr w,SinglePortProgram.coherent tr w,
    anchored tr w a.occupied,SinglePortProgram.guards tr w,noLoop tr w⟩,?_⟩
  intro J m
  refine ⟨List.mem_append_right _ m,?_⟩
  intro i real inside
  obtain ⟨v,rfl⟩ := SinglePortScan.readPoint tr w m real inside
  obtain ⟨V₀,V₁,h,p⟩ := a.prior _ m v
  obtain ⟨X,Y,r⟩ := w.automatic _ _ _ h
  obtain ⟨off,mate,both⟩ := acquired r.moved tr.cuts m p
  have ok : Ready z (state tr w).M w.h J v X Y :=
    ⟨r.row,r.col,r.live,r.slots,r.self (List.mem_append_right _ m),off,mate,
     fullReal r m tr.cuts mate both,r.regular,r.determinant,r.balanced⟩
  exact ⟨X,Y,SinglePortState.live tr w ok m⟩

theorem covered (a : Scope z) (m : J ∈ z.new) : Known (state tr w) J :=
  a.covered _ m

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

theorem normal (tr : ParityInvariant.Trace u sc π z)
    (base : Basis (ParityPad.matrix u) u.rows B) (prior : Prior z g)
    (sourceFree : ∀ J ∈ z.new, Normal z J)
    (routes : ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ L, Route z g J v L)
    (openLine : Occupied z) : Scope z := by
  refine ⟨openLine,fun _ hj _ m nz _ lo => coveredBelow tr.cuts (sourceFree _ hj) _ m nz lo,?_⟩
  intro J m v
  obtain ⟨L,h⟩ := routes _ m v
  obtain ⟨r,c,perm,inside⟩ := SinglePortInterior.build h prior m
  exact ⟨r,c,inside,normalPattern prior h (sourceFree _ m) (update z base).2.1 perm⟩

variable [DecidableLE Q]
def begin (qsc : Scalars Q) (a : Scope z) (q : z.new = H :: rs) :=
  SinglePortDriver.entry tr w qsc (activation tr w a) q

theorem next (qsc : Scalars Q) (a : Scope z) (q : z.new = H :: rs) :
    let p := (begin tr w qsc a q).program
    let b := p.finish
    Basis (ParityPad.matrix u) u.rows B' ∧ Terminated b p.queue H ∧
    Active b p.queue ∧ BT1 b (ParityPad.matrix u) u.rows B' z.N' (coeff p w.fit) ∧
    Axis b B' z.N' ∧ (∀ e ∈ lines u, π.map (amount B' b.p.a e) = target u sc e) ∧
    ∀ J ∈ p.queue, Known b J ∧ ∀ v ∈ ends b.w.G, b.w.S J v = true →
      ∃ X Y, Live b J v X Y ∧ RebuildMove.cost b.w (localKeys b.w b.cs J) (X++Y) b.p = 0 := by
  let p := (begin tr w qsc a q).program
  have init := activation tr w a
  obtain ⟨live,r,_⟩ := checked init p
  refine ⟨w.basis,terminated qsc (begin tr w qsc a q),live,finalRep p init (beginRep tr w),
    finalAxis p (beginAxis tr w),linePrices tr w r,?_⟩
  intro J m
  exact ⟨known r (covered tr w a (still p m)),localWitnesses init p
    (fun _ h => covered tr w a h) J m⟩

#print axioms normalPattern
#print axioms acquired
#print axioms activation
#print axioms covered
#print axioms normal
#print axioms next

end BoardOrigin
