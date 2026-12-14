import RebuildDropDual
import RebuildChildren
/-! Construct the smaller chart at zero price. The live axes are
masked *after* Schur elimination. No post-elimination witness,
post-elimination feasibility or inverse matrix is provided as data. -/
namespace RebuildRetire
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildGraft RebuildGraftDual RebuildBorderShape RebuildBorder
  RebuildDropDual RebuildChildren

variable {F P : Type} {s : State F P} {k i : Nat}

def shorter (w : World) (k : Nat) := ends w.G ++ ends ((w.keys.erase k).map w.t)

theorem panel (hk : k ∈ s.w.keys) : s.w.panel.Perm (R s k :: C s k :: shorter s.w k) := by
  have p := ParityLayout.ends_perm ((List.perm_cons_erase hk).map s.w.t)
  rw [List.map_cons,show s.w.t k = (R s k,C s k) from rfl,ends] at p
  exact (p.append_left _).trans (List.perm_middle.trans (List.perm_middle.cons _))

def shrink (s : State F P) (k : Nat) (hk : k ∈ s.w.keys) : World where
  G := s.w.G
  S := s.w.S
  t := s.w.t
  keys := s.w.keys.erase k
  unique := s.w.unique.erase _
  labels := (List.nodup_cons.mp (List.nodup_cons.mp
    ((panel hk).nodup_iff.mp s.w.labels)).2).2
  real := fun _ m => s.w.real _ (List.mem_of_mem_erase m)
  own := fun _ m _ n => s.w.own _ (List.mem_of_mem_erase m) _ (List.mem_of_mem_erase n)

variable [Field F]

def retired (s : State F P) (k : Nat) (hk : k ∈ s.w.keys) : State F P where
  w := shrink s k hk
  cs := s.cs.erase k
  M := fun i j => if i ∈ shorter s.w k ∧ j ∈ shorter s.w k then
    schur s.M (R s k) (C s k) i j else 0
  p := s.p
  nd := s.nd.erase _
  keys := by
    intro j h
    obtain ⟨ne,m⟩ := s.w.unique.mem_erase_iff.mp h
    exact s.nd.mem_erase_iff.mpr ⟨ne,s.keys m⟩

variable (hk : k ∈ s.w.keys)
include hk

theorem ext : Ext (retired s k hk) s k :=
  ⟨rfl,rfl,rfl,List.perm_cons_erase hk,List.perm_cons_erase (s.keys hk)⟩

theorem supported : Supported (retired s k hk) := by
  intro i j nz
  change (if i ∈ shorter s.w k ∧ j ∈ shorter s.w k then
    schur s.M (R s k) (C s k) i j else 0) ≠ 0 at nz
  split at nz
  · exact ‹i ∈ shorter s.w k ∧ j ∈ shorter s.w k›
  exact False.elim (nz rfl)

theorem nonempty (old : InhabitedKeys s.w) : InhabitedKeys (retired s k hk).w :=
  fun _ h => old _ (List.mem_of_mem_erase h)

omit hk in
def Seal (s : State F P) (k : Nat) :=
  s.M (R s k) (C s k) ≠ 0 ∧
  ((∀ i ∈ s.w.panel, i ≠ R s k → s.w.S k i = false → s.M i (C s k) = 0) ∨
   (∀ j ∈ s.w.panel, j ≠ C s k → s.w.S k j = false → s.M (R s k) j = 0))

variable [IntModule P] [LE P]
theorem border (valid : Feasible s.w s.cs s.M s.p) (coh : Coherent s.w s.cs)
    (latch : Seal s k) (zero : s.p.q k = 0) : Border (retired s k hk) s k := by
  refine ⟨ext hk,fun _ _ => rfl,fun _ _ => rfl,?_,zero,(valid.paid _ hk).trans zero,
    latch.1,?_,?_⟩
  · intro j hj
    obtain ⟨ne,m⟩ := s.nd.mem_erase_iff.mp hj
    exact coh.other _ hk _ m ne
  · intro i hi j hj
    change schur s.M (R s k) (C s k) i j =
      if i ∈ shorter s.w k ∧ j ∈ shorter s.w k then
        schur s.M (R s k) (C s k) i j else 0
    exact (ite_eq_left (And.intro hi hj)).symm
  rcases latch.2 with x|y
  · exact .inl (fun _ m h => x _ (insidePanel (ext hk) m) (oldAway (ext hk) m).1 h)
  exact .inr (fun _ m h => y _ (insidePanel (ext hk) m) (oldAway (ext hk) m).2 h)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem retiredValid (valid : Feasible s.w s.cs s.M s.p) (coh : Coherent s.w s.cs)
    (latch : Seal s k) (zero : s.p.q k = 0) :
    let b := retired s k hk
    Feasible b.w b.cs b.M b.p ∧ Coherent b.w b.cs :=
  ⟨dropValid (border hk valid coh latch zero) valid (supported hk),
    lowerCoherent (border hk valid coh latch zero) coh⟩

#print axioms panel
#print axioms ext
#print axioms supported
#print axioms nonempty
#print axioms border
#print axioms retiredValid

end RebuildRetire
