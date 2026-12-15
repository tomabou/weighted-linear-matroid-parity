import RebuildBorder

/-! Adding or deleting the actual pair, for any ancestor or disjoint
parent still waiting. The backward implication reorders the live lists
and strips the two labels. -/
namespace RebuildExchange
open Lean.Grind ParityBud ParityOptimal ParityConnectGate RebuildGeometry
  RebuildMove RebuildLive RebuildGraft RebuildBorderShape RebuildBorder
variable {F P : Type} [Field F] [IntModule P]
  {s b : State F P} {k J v i : Nat} {X Y : List Nat}

theorem oldPanel (f : Live s J v X Y) : v::(X++Y) ⊆ s.w.panel := by
  intro i m
  rcases List.mem_cons.mp m with rfl|hit
  · exact List.mem_append_left _ f.1.foot.vertex
  exact f.1.foot.panel hit

omit [Field F] [IntModule P] in
theorem outside (f : Footprint s.w J v (X++Y))
    (sep : ∀ x, s.w.S k x = true → s.w.S J x = false) :
    ∀ i ∈ X++Y, s.w.S k i = false := by
  intro i hi
  cases e : s.w.S k i
  · rfl
  exact False.elim (Bool.false_ne_true ((sep _ e).symm.trans
    (f.inside i (List.mem_cons_of_mem _ hi))))

variable (a : Border s b k)
include a

theorem extend (loc : BelowOrAway s.w k J) (f : Live s J v X Y) : Waiting b J v := by
  have shape : Shape s J v X Y := ⟨f.1.foot,f.2⟩
  have sub := f.1.foot.panel
  have nd := (List.nodup_cons.mp f.1.foot.nd).2
  rcases loc with low|dis
  · have l := plus a (oldPanel f) f.1.foot.parent low
    obtain ⟨ft,slots⟩ := forward a.toExt l shape
    exact ⟨_,_,⟨ft,(detIn a sub nd).mpr f.1.det,(feeIn a sub).trans f.1.gap⟩,slots⟩
  have l := stay a (oldPanel f) f.1.foot.parent dis
  obtain ⟨ft,slots⟩ := forward a.toExt l shape
  exact ⟨_,_,⟨ft,(detOut a sub nd (outside f.1.foot dis)).mpr f.1.det,
    (feeOut a sub).trans f.1.gap⟩,slots⟩

theorem strip (jm : J ∈ s.w.keys) (low : k ≠ J ∧ Below s.w.S k J)
    (live : Live b J v (R s k::X) (C s k::Y)) : Live s J v X Y := by
  have order : (v::((R s k::X)++(C s k::Y))).Perm (R s k::C s k::v::(X++Y)) :=
    ((ParityProgressEdit.add_pair.cons v).trans (.swap _ _ _)).trans
      ((List.Perm.swap _ _ _).cons _)
  have cleanPanel : v::(X++Y) ⊆ s.w.panel := by
    have n := order.nodup_iff.mp live.1.foot.nd
    have r := (List.nodup_cons.mp n).1
    have c := (List.nodup_cons.mp (List.nodup_cons.mp n).2).1
    intro i hi
    have m := oldPanel live (order.mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
    apply clean a.toExt m
    · rintro rfl; exact r (List.mem_cons_of_mem _ hi)
    rintro rfl; exact c hi
  obtain ⟨ft,slots⟩ := backward a.toExt (plus a cleanPanel jm low) jm
    ⟨live.1.foot,live.2⟩
  exact ⟨⟨ft,(detIn a ft.panel (List.nodup_cons.mp ft.nd).2).mp live.1.det,
    (feeIn a ft.panel).symm.trans live.1.gap⟩,slots⟩

theorem retire (jm : J ∈ s.w.keys) (loc : BelowOrAway s.w k J)
    (f : Live b J v X Y) : Waiting s J v := by
  rcases loc with low|dis
  · obtain ⟨r,c⟩ := inCut a jm low
    obtain ⟨x,y⟩ := f.2 _ (member a.toExt)
    rw [a.cuts,a.wires] at x y
    have px := List.perm_cons_erase (x.mpr r)
    have py := List.perm_cons_erase (y.mpr c)
    exact ⟨_,_,strip a jm low (RebuildLive.ordered f px py)⟩
  obtain ⟨r,c⟩ := outCut a jm dis
  have sub : v::(X++Y) ⊆ s.w.panel := by
    intro i hi
    have inH := f.1.foot.inside _ hi
    rw [a.cuts] at inH
    apply clean a.toExt (oldPanel f hi)
    · intro e; rw [e,r] at inH; contradiction
    intro e; rw [e,c] at inH; contradiction
  obtain ⟨ft,slots⟩ := backward a.toExt (stay a sub jm dis) jm ⟨f.1.foot,f.2⟩
  exact ⟨_,_,⟨ft,(detOut a ft.panel (List.nodup_cons.mp ft.nd).2
    (outside ft dis)).mp f.1.det,(feeOut a ft.panel).symm.trans f.1.gap⟩,slots⟩

theorem transport (jm : J ∈ s.w.keys) (loc : BelowOrAway s.w k J) :
    Waiting s J v ↔ Waiting b J v :=
  ⟨fun ⟨_,_,f⟩ => extend a loc f,fun ⟨_,_,f⟩ => retire a jm loc f⟩

#print axioms oldPanel
#print axioms outside
#print axioms extend
#print axioms strip
#print axioms retire
#print axioms transport
end RebuildExchange
