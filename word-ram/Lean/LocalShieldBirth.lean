import LocalShield
/-! Exact tip-price equality and shield propagation from actual births. -/
namespace LocalShield
open LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  {x y : Nat} {w : World}
  {b c : State F P} {f g : Nat → Nat} {B N ks : List Nat} {j k : Nat}
open LocalOne RebuildGateMove RebuildGateBirth RebuildSegment
variable {M : Nat → Nat → F} {i : Nat}
variable [DecidableEq F] [DecidableEq P] (e : Entrance s rs H d)
open RebuildDropDual

theorem tipCost :
    sep (result e).w.S (result e).p.q (result e).cs (tip (result e).w (key s)) e.g =
      (result e).p.a (tip (result e).w (key s)) + (result e).p.a e.g := by
  have h := legal e
  have r := LocalSplice.price e
  have t := RebuildSegment.segment h (outsidePivot e) (insidePivot e)
  have same : ∀ cs : List Nat, cs ⊆ (base e).cs →
      sep (base e).w.S (base e).p.q cs (tip (base e).w (key s)) e.g =
      sep (base e).w.S (base e).p.q cs (bud (base e).w (key s)) e.g := by
    intro cs sub
    induction cs with
    | nil => rfl
    | cons k ks ih =>
      rw [sep,sep,equalSide h (sub List.mem_cons_self),
        ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
  have hg : e.g ∈ (base e).w.panel := by
    rw [base,LocalReserve.panel]
    exact (inPanel e.work.active.valid e.link).2
  rw [separations (ext e)]
  change sep (base e).w.S (base e).p.q (base e).cs (tip (base e).w (key s)) e.g =
    (born h e.r e.g).p.a (tip (base e).w (key s)) + (born h e.r e.g).p.a e.g
  rw [same _ (List.Subset.refl _),tipPrice,oldPrice h _ _ hg,RebuildBirth.fee]
  grind only

theorem sealNew (p : (ends s.w.G).Perm (B++N)) (a : Axis s B N)
    (real : e.g ∈ ends s.w.G) : Inner (result e) (key s) e.g := by
  refine ⟨real,insidePivot e,⟨tipEdge e,tipCost e⟩,?_⟩
  intro i nz
  cases h : (result e).w.S (key s) i
  · exact False.elim (shieldPivot e p a h nz)
  rfl

theorem impulseOf (diff : (result e).M i j ≠ s.M i j) :
    Impulse (result e).w (key s) s.M i j ∨ Impulse (result e).w (key s) s.M j i := by
  have support : Supported (base e) := by
    intro i j m
    rw [base,LocalReserve.panel]
    exact e.work.active.valid.support i j m
  exact (birthEffect (legal e) support (outsidePivot e) (insidePivot e) diff).imp And.left And.left

theorem stillOld (h : Inner s J x) (m : J ∈ s.w.keys)
    (u : Uniform (result e).w J (key s)) : Inner (result e) J x := by
  have x0 : x ∈ s.w.panel := List.mem_append_left _ h.real
  have r := (oldMask e m x0).trans h.inside
  have hold (i) (t : Touch s.M x i) : (result e).w.S J i = true := by
    have hi := t.elim (fun z => (e.work.active.valid.support _ _ z).2)
      (fun z => (e.work.active.valid.support _ _ z).1)
    exact (oldMask e m hi).trans (h.shield _ t)
  have fix (i) : Touch (result e).M x i ↔ Touch s.M x i :=
    fixedBy u r hold (impulseOf e) (impulseOf e)
  refine ⟨h.real,r,?_,fun i n => hold _ ((fix _).mp n)⟩
  rw [oldTip e m]
  have t : tip s.w J ∈ s.w.panel := List.mem_append_right _ (slotEnd m (tipSlot _ _))
  have eq : ∀ i ∈ s.w.panel, (result e).p.a i = s.p.a i := by
    intro i hi
    apply (ext e).oldA
    rw [base,LocalReserve.panel]
    exact hi
  refine ⟨((fix _).mpr h.marked.1.symm).symm,?_⟩
  rw [eq _ t,eq _ x0,separations (ext e)]
  exact (sameSep (H:=H) (U:=portion e) (up:=up e) (List.Subset.refl _) t x0).trans h.marked.2

#print axioms tipCost
#print axioms sealNew
#print axioms impulseOf
#print axioms stillOld

end LocalShield
