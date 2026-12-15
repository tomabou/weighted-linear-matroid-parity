import BoardPositionFrame
/-! A reversed swing has a minus target (the old entry). Its contact
with the exterior sender comes from the old book's parent link,
not from treating the target as a plus. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityShieldPort ForestLine.Executable
open ForestLine (Touch)
open Heritage (Child)
open PortController (grand)
set_option maxHeartbeats 3100000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w v : Books P}
  {i j k t b d y r x : Nat} {g g' : Tray F} {δ : Lex P}
  {routes : Nat→List Nat} {c : Cutout}

variable [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]


theorem PositionFrame.uncharged (basis : g'.B=g.B)
    (cover : ∀i,w.sets k i=true → Gauge.exposed g' w k i → Gauge.exposed g w k i) :
    PositionFrame u g g' w w k :=
  ⟨basis,rfl,fun _=>Iff.rfl,fun _ _=>rfl,rfl,fun _ _=>rfl,fun _ _ _=>rfl,
    fun _ _=>rfl,cover⟩

theorem PositionFrame.scrub (h : Station sc u s w) (p : s.desk.Direct y r)
    (own : s.mark (s.desk.s.g.block y)=some (s.desk.s.entry y)) (mk : k∈w.cs) :
    PositionFrame u s.desk.shelf (s.desk.scrub y r).shelf w w k :=
  .uncharged rfl (fun _ pos=>exposedScrub h.ports h.escrow.toNetwork h.armed.ready.live
    p.plus p.parent p.hit own mk pos)

theorem PositionFrame.swing (h : Station sc u s w) (p : s.desk.s.Turning sc d r)
    (own : s.mark (s.desk.s.g.block d)=some d) (mk : k∈w.cs) :
    PositionFrame u s.desk.shelf (s.desk.swing d r).shelf w w k := by
  refine PositionFrame.uncharged rfl ?_
  intro i inn ex
  let a := s.desk
  let y := a.s.entry d
  let net := h.escrow.toNetwork
  have live := h.armed.ready.live
  have contact : Touch a.shelf.M r y := live.links _ _ p.sends p.parent
  have tag : s.mark (a.s.g.block y)=some d := by rw [p.marked.2];exact own
  have axis : y∈a.shelf.axes := (Shelf.places live.sparse contact).2
  have out : a.s.g.block y≠a.s.g.block r := by
    rw [p.marked.2]
    intro eq
    exact Nat.lt_irrefl _ ((congrArg a.s.depth eq) ▸
      (live.book.parent _ _ p.sends p.parent).2.1)
  have pivot (eq : i=y) : Gauge.exposed a.shelf w k i := by
    subst i
    exact ⟨r,outsideByBlock net mk inn out,contact.symm⟩
  obtain ⟨j,away,edge⟩ := ex
  by_cases old : Touch a.shelf.M i j
  · exact ⟨j,away,old⟩
  have new : w.sets k j=false :=
    Bool.eq_false_iff.mpr (fun on=>Bool.false_ne_true (away.symm.trans (cabin_iff.mpr (.inl on))))
  have donor (eq : j=y) (hit : Touch a.shelf.M i d) : Gauge.exposed a.shelf w k i := by
    refine ⟨d,Bool.eq_false_iff.mpr ?_,hit⟩
    intro yes
    rcases cabin_iff.mp yes with inside|gate
    · exact Bool.false_ne_true (((net.marks _ _ own).2.2 _ mk).symm.trans inside)
    have z : d=(w.link k).1 ∨ d=(w.link k).2 := by
      rw [gate]
      unfold bud
      split <;> first | exact .inl rfl | exact .inr rfl
    have on := h.ports.donor net mk tag axis p.different z
    exact Bool.false_ne_true (new.symm.trans (eq.symm ▸ on))
  change Touch (ParityProjection.perform a.shelf.M (a.operation d r)) i j at edge
  rcases edge with ij|ji
  · have diff : ParityProjection.perform a.shelf.M (a.operation d r) i j≠a.shelf.M i j :=
      fun eq=>old (.inl (eq ▸ ij))
    exact (ForestLine.CutShear.shifted diff).elim (fun e=>donor e.1 (.inl e.2))
      (fun e=>pivot e.1)
  have diff : ParityProjection.perform a.shelf.M (a.operation d r) j i≠a.shelf.M j i :=
    fun eq=>old (.inr (eq ▸ ji))
  exact (ForestLine.CutShear.shifted diff).elim (fun e=>pivot e.1)
    (fun e=>donor e.1 (.inr e.2))

#print axioms PositionFrame.scrub
#print axioms PositionFrame.swing
end PortChart.Exit.Reopen.Gauge
