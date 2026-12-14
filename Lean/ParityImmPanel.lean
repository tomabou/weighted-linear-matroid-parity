import ParityImmApply
import ParityImmFrame
import ParityImmMiss
import ParityImmIdle

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Construct the first genuine normal cut and prove both query misses.
The tip and eliminated gate have no external entry and are omitted
from the candidate list. The bud is a receiver. -/
namespace ImmPanel
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityPricePlain
  ParityPriceMotion ParityBud ParityPad ParityCollision ParityBridge ImmReady
  ParityNonzero ImmBuild ParityGrowthWave ParityGuard
variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] (sc : Scalars P)
  {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat} (b : Ready u t z r g a)
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
  (out : ParityGrowthSolve.run u sc t = some z)

def pts (g : Nat) := D u :: (ends (lines u)).filter (fun i => decide (i≠g))
abbrev front (t : ParityInit.Table Nat F) (z : Result P) (r g a : Nat) :=
  ImmFrame.frame u t z g a (t.B++[row u t r])

noncomputable def units (b : Ready u t z r g a) (w : Certificate u sc t z) :=
  ImmUnits.U u t.B z.h (ParityPricePlain.graph u t z.h z.time) z.forest g (D u)
    (book u sc w.whole w.form) w.law (front u t z r g a) (ImmFrame.compat u b _)

include v b w out in
theorem patch : ImmAtlas.Patch (book u sc w.whole w.form) z.forest
    (G u t z r g a) r g a (T u) (D u) (units u sc b w) := by
  refine ⟨w.law,ImmApply.edits u sc b v w out,paths u b sc v,fresh u _ (.inl rfl),
    fresh u _ (.inr rfl),b.data.together,b.data.parent,b.data.gate,
    ImmData.leaf u sc v w out b.data,ImmFrame.sender _ _ _ _ _ _,ImmFrame.names _ _ _ _ _ _,
    ImmFrame.tip _ _ _ _ _ _,ImmFrame.bud _ _ _ _ _ _,ImmFrame.effective u b _,?_,rfl,rfl,?_⟩
  · rintro _ ⟨k,hk,_,rfl⟩
    exact ⟨k,(enabled u t _ hk).2,ImmFrame.confined u b _ k hk⟩
  · intro k y h p e
    exact ImmUnits.inlet _ _ _ _ _ _ _ (book u sc w.whole w.form) w.law _
      (ImmFrame.compat u b _) k y p h e

noncomputable def panel (b : Ready u t z r g a) (v : ParityPriceEvent.Valid u sc t)
    (w : Certificate u sc t z) (out : ParityGrowthSolve.run u sc t = some z) :
    ParityExplore.Panel F (Lex P) where
  B := t.B
  N := t.N
  D := [row u t r]
  E := [col u t r]
  U := []
  W := []
  M := table u t r g a
  K := aux u t r g a
  g := front u t z r g a
  units := units u sc b w
  graph := G u t z r g a
  atlas := ImmAtlas.atlas (patch u sc b v w out)
  dual := ImmBuild.dual u b sc v w
  pts := pts u g

include v b w out
theorem valid : ParityExplore.Valid u (panel u sc b v w out) := by
  have d := patch u sc b v w out
  have m := rep u b sc v
  refine ⟨v.part,ImmApply.nodup u sc v r,m.2.1,?_,rfl,ImmFrame.group u b _,
    ImmAtlas.localPorts d,ImmAtlas.marks d,ImmAtlas.real d,m.1⟩
  intro i si
  have li := ImmAtlas.live d si
  have ne : i ≠ g := by
    intro e
    subst i
    have q := (d.role g).mp si
    rw [b.data.sg] at q
    contradiction
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨li,decide_eq_true ne⟩)

theorem miss : ParityExplore.meet (panel u sc b v w out) = none := by
  let p := panel u sc b v w out
  have h := valid u sc b v w out
  exact (ParitySenderScan.missed p.atlas p.dual (ParityExplore.dis h) h.live).mpr
    (ImmMiss.noStrong (patch u sc b v w out) b.data.links.2)

theorem neutral : ParityExplore.discover (panel u sc b v w out) = none := by
  let p := panel u sc b v w out
  have h := valid u sc b v w out
  cases e : ParityExplore.discover p with
  | none => rfl
  | some hit =>
    obtain ⟨i,j⟩ := hit
    obtain ⟨ne,si,sj,E⟩ := ParityExplore.discovered h e
    have d := patch u sc b v w out
    have it := ImmAtlas.old d (ImmAtlas.live d si)
    have jd : j ≠ D u := by
      intro eq
      subst j
      change (front u t z r g a).role (D u) = .idle at sj
      rw [front,ImmFrame.budRole] at sj
      contradiction
    have jt : j ≠ T u := by
      intro eq
      subst j
      have k := (d.edit.tip i).mp (d.edit.rev _ _ E)
      have m : i = a ∨ i = g := by have := it.2; grind
      apply ne
      change (front u t z r g a).block i = (front u t z r g a).block (T u)
      rw [d.tip,d.block i (ImmAtlas.live d si)]
      rcases m with e|e
      · rw [e,b.data.together]
      · rw [e]
    have old := d.edit.real i j it.1 it.2 jt jd E
    have orig : (ParityGrowth.frame u t.B z.h z.forest).role j = .idle := by
      change (front u t z r g a).role j = .idle at sj
      simpa only [front,ImmFrame.frame,if_neg jd] using sj
    exact False.elim (ImmIdle.closed u sc v w out b i j ((d.role i).mp si) orig old)

theorem closed : Closed (front u t z r g a) (table u t r g a) :=
  ParityExplore.closed (valid u sc b v w out) (miss u sc b v w out) (neutral u sc b v w out)

#print axioms patch
#print axioms valid
#print axioms miss
#print axioms neutral
#print axioms closed
end ImmPanel
