import SinglePortScan
import RebuildProgram
/-! Interface from the real augmentation to every computed local
instruction, not a list of prevalidated intermediate states. All
guards, feasibility, witnesses and the child list are proved on the
output of the same program. Program generation and its running time
are distinct tasks. -/
namespace SinglePortProgram
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision
  ParityPeelPass ParitySource ParityInvariantPost ParityInvariantPrice
  ParityUnperturb ParityInvariantCarry ParityConnectGate
  SinglePortOldSlots SinglePortLines SinglePortInterior SinglePortReady
  SinglePortFootprint SinglePortState RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildHistory RebuildFamily
  RebuildChildren RebuildVirtual RebuildScan RebuildStart RebuildGateGeometry
  RebuildGateMove RebuildMachine RebuildProgram RebuildGraftDual
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat}
  [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {π : Forget Q P}

def Occupied (z : Collision u B B' Q) :=
  ∀ k ∈ keys z, ∃ e ∈ lines u, z.dual.S k e.1 = true

variable (tr : ParityInvariant.Trace u sc π z) (w : Follow u sc π z)

theorem anchored (openLine : Occupied z) : InhabitedKeys (state tr w).w := by
  intro k hk
  obtain ⟨e,m,h⟩ := openLine _ hk
  exact ⟨e.1,ParityTight.ends_iff.mpr ⟨_,m,.inl rfl⟩,h⟩

theorem coherent : Coherent (state tr w).w (state tr w).cs :=
  ⟨z.slots.lam,fun _ hk _ m ne => (indexed z hk).2.other _ m ne⟩

theorem noLoop : NoLoop (state tr w).M := by
  intro i
  apply Classical.byContradiction
  intro nz
  obtain ⟨x,y⟩ := w.support _ _ nz
  exact disjoint z y x

theorem guards : Guards (state tr w) := by
  intro k hk
  obtain ⟨a,p⟩ := indexed z hk
  obtain ⟨nz,left,right⟩ := w.normalized _ a
  obtain ⟨row,col⟩ := positioned z a
  refine ⟨nz,?_⟩
  intro i j hit m
  have same (i j) (eq : (active z k).mark i = (active z k).mark j) :
      z.dual.S k i = z.dual.S k j := by
    have l := p.same i
    have r := p.same j
    unfold inside at l r
    rw [eq] at l
    grind
  change i = (active z k).row ∨ i = (active z k).col at m
  rcases m with rfl|rfl
  · have e : (state tr w).M (active z k).row j ≠ 0 := by
      rcases hit with e|e
      · exact e
      exact False.elim (disjoint z (w.support _ _ e).2 row)
    by_cases y : j = (active z k).col
    · exact .inr (.inr y)
    have inside : (active z k).mark j = true := by
      cases eq : (active z k).mark j
      · exact False.elim (e (left j eq y))
      rfl
    exact .inl (same _ _ ((active z k).mr.trans inside.symm))
  have e : (state tr w).M j (active z k).col ≠ 0 := by
    rcases hit with e|e
    · exact False.elim (disjoint z col (w.support _ _ e).1)
    exact e
  by_cases x : j = (active z k).row
  · exact .inr (.inl x)
  have outside : (active z k).mark j = false := by
    cases eq : (active z k).mark j
    · rfl
    exact False.elim (e (right j eq x))
  exact .inl (same _ _ ((active z k).mc.trans outside.symm))

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  [DecidableLE Q]

theorem nextProgram (qsc : Scalars Q) (tr : ParityInvariant.Trace u sc π z)
    (base : Basis (ParityPad.matrix u) u.rows B) (prior : Prior z g)
    (sourceFree : ∀ J ∈ z.new, Normal z J)
    (routes : ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ L, Route z g J v L)
    (openLine : Occupied z) :
    ∃ w : Follow u sc π z,
      let s := state tr w
      Active s z.new ∧
      (∀ H ∈ z.new, ∃ i j, scan qsc s H blank blank = .encounter i j ∧
        Conflict s H blank blank i j ∧ (i = tip s.w H ∨ j = tip s.w H)) ∧
      ∀ p : Program qsc s z.new, Active p.finish p.queue ∧ Run s p.log p.finish ∧
        ∀ H ∈ p.queue,
          (∀ v ∈ ends p.finish.w.G, p.finish.w.S H v = true →
            ∃ X Y, Live p.finish H v X Y ∧
              RebuildMove.cost p.finish.w (localKeys p.finish.w p.finish.cs H)
                (X++Y) p.finish.p = 0) ∧
          (0 < p.finish.p.q H → ∀ a σ, Bare p.finish.w (children p.finish.w H) a →
            Sound p.finish H a σ (scan qsc p.finish H a σ)) := by
  obtain ⟨w,valid,start⟩ := SinglePortScan.cycle qsc tr base prior sourceFree routes
  let s := state tr w
  have init : Active s z.new :=
    ⟨⟨valid,coherent tr w,anchored tr w openLine,guards tr w,noLoop tr w⟩,
      fun _ m => ⟨(start _ m).1,(start _ m).2.2.1⟩⟩
  refine ⟨w,init,?_,?_⟩
  · intro H hm
    obtain ⟨i,hi,inside⟩ := init.occupied _ (init.pending H hm).1
    exact RebuildStart.first qsc valid (laminar init.toHealthy)
      ((init.pending H hm).2 _ hi inside)
  intro p
  obtain ⟨a,r,_⟩ := checked init p
  refine ⟨a,r,?_⟩
  intro H hm
  have active : ∀ J ∈ z.new, Known s J := fun _ hj _ m nz _ low =>
    coveredBelow tr.cuts (sourceFree _ hj) _ m nz low
  exact ⟨localWitnesses init p active H hm,
    fun pos _ σ bare => resumes init p H hm pos bare σ⟩

#print axioms anchored
#print axioms coherent
#print axioms noLoop
#print axioms guards
#print axioms nextProgram

end SinglePortProgram
