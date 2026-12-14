import PortChartMotionWake

/-! Direct projection and orientation reversal preserve the single-port and maximal-owner invariants. A silent source cannot be a projection target; any new incident nonzero would therefore already have an old incident donor. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ParityProjection (perform Op)
omit [IntModule P] [DecidableEq F] [LE P] [DecidableLE P] in
theorem Silent.project {op : Op Nat} (q : Silent a i) (diff : i≠op.y) :
    ∀ j,¬Touch (perform a.shelf.M op) i j := by
  intro j h
  rcases h with nz|nz
  · have delta : perform a.shelf.M op i j≠a.shelf.M i j :=
      fun e=>q _ (.inl (e ▸ nz))
    rcases ForestLine.CutShear.shifted delta with ⟨_,hit⟩|⟨e,_⟩
    · exact q _ (.inl hit)
    exact diff e
  have delta : perform a.shelf.M op j i≠a.shelf.M j i :=
    fun e=>q _ (.inr (e ▸ nz))
  rcases ForestLine.CutShear.shifted delta with ⟨e,_⟩|⟨_,hit⟩
  · exact diff e
  exact q _ (.inr hit)

omit [IntModule P] [DecidableEq F] [LE P] [DecidableLE P] in
theorem Plain.scrub (z : Plain u a mark) (h : Network u a mark w)
    (key : mark (a.s.g.block i)=some d) (r : Nat) : Plain u (a.scrub i r) mark := by
  refine ⟨z.root,z.tiny,?_⟩
  intro e m bare
  change mark (a.s.g.block e.1)=none at bare
  rcases z.align e m bare with normal|⟨opp,plus,also,free,silent⟩
  · exact .inl normal
  have diff : e.2≠i := by
    intro eq
    rw [h.whole e m,eq,key] at bare;contradiction
  exact .inr ⟨opp,plus,also,free,silent.project (op:=a.clearOp i r) diff⟩

omit [IntModule P] [DecidableEq F] [LE P] [DecidableLE P] in
theorem Ports.scrub (z : Ports a mark w) (i r : Nat) : Ports (a.scrub i r) mark w :=
  ⟨z.cover,z.top,z.sweep⟩

omit [DecidableEq F] [DecidableLE P] in
theorem Plain.swing (z : Plain u a mark) (h : Network u a mark w)
    (key : mark (a.s.g.block d)=some d) (turn : a.s.Turning sc d r) :
    Plain u (a.swing d r) mark := by
  have empty (i : Nat) : (a.s.reorient d).prev (a.s.g.block i)=none ↔
      a.s.prev (a.s.g.block i)=none := by simp [Book.reorient]
  refine ⟨?_,z.tiny,?_⟩
  · intro i plus pr
    have no := (empty i).mp pr
    have ext : a.s.g.block i≠a.s.g.block d := by
      intro e;rw [e,turn.parent] at no;contradiction
    exact z.root i ((Book.Turning.outside ext).symm.trans plus) no
  intro e m off
  change mark (a.s.g.block e.1)=none at off
  have ext : a.s.g.block e.1≠a.s.g.block d := by
    intro q;rw [q,key] at off;contradiction
  have out : a.s.g.block e.2≠a.s.g.block d := fun q=>ext ((h.whole e m).trans q)
  have x := Book.Turning.outside ext
  have y := Book.Turning.outside out
  rcases z.align e m off with ⟨side,role,hx⟩|⟨opp,plus,also,free,silent⟩
  · exact .inl ⟨side,x.trans (role.trans (congrArg _ y.symm)),
      hx.imp (fun ne pr=>ne ((empty e.1).mp pr)) (fun idle=>x.trans idle)⟩
  have diff : e.2≠a.s.entry d :=
    fun eq=>out ((congrArg _ eq).trans turn.marked.2)
  exact .inr ⟨opp,x.trans plus,y.trans also,(empty _).mpr free,
    silent.project (op:=a.operation d r) diff⟩

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Ports.swing (z : Ports a mark w) (h : Network u a mark w)
    (key : mark (a.s.g.block d)=some d) (r : Nat) :
    Ports (a.swing d r) mark w := by
  refine ⟨z.cover,z.top,?_⟩
  intro k b mb i mi ik diff op
  change a.s.g.block i=k at ik
  by_cases eq : k=a.s.g.block d
  · have e : b=d := Option.some.inj (mb.symm.trans (eq.symm ▸ key))
    subst b
    have e' := ik.trans eq
    have on : a.s.candidate i=true := op.resolve_right
      (fun idle=>(Desk.LiveState.swingIdle idle).2 e')
    simp [Desk.swing,Book.reorient,e',on,diff,reverseRole]
  have x := Book.Turning.outside (s:=a.s) (i:=i) (d:=d) (fun e=>eq (ik.symm.trans e))
  have bk := (h.marks k b mb).2.1
  have y := Book.Turning.outside (s:=a.s) (i:=b) (d:=d) (fun e=>eq (bk.symm.trans e))
  have pre : a.s.candidate i=true ∨ a.s.g.role i=.idle :=
    op.imp_right (fun q=>x.symm.trans q)
  exact x.trans ((z.sweep k b mb i mi ik diff pre).trans (congrArg _ y.symm))

#print axioms Plain.scrub
#print axioms Plain.swing
#print axioms Ports.swing
end Exit
end PortChart
