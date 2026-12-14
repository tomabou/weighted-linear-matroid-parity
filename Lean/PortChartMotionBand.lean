import PortChartMotionTurn

/-! Exact key and role readback through a non-source fold. In particular, all and only the outer block except its bud is entered on the new cut, while the other keys remain pointwise recognizable. -/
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

open ForestLine.Executable.Desk (Response)
open ForestLine.Executable (Shelf)
namespace Band
variable (fresh : a.shelf.Fresh (a.tag c t b)) (plan : a.s.Plan c t b)
  (stem : a.s.before c=some r)
omit [DecidableEq F] [DecidableLE P]

include plan fresh in
theorem outside (on : i∈(a.clip c t b).shelf.axes)
    (off : (a.clip c t b).s.g.block i≠a.s.tipKey c) :
    i∈a.shelf.axes ∧ ¬a.s.activeKey c (a.s.g.block i) ∧
    (a.clip c t b).s.g.block i=a.s.g.block i := by
  rcases ForestLine.Executable.Shelf.axisRead.mp on with old|⟨_,item⟩
  · have read := (Book.oldAxis fresh old).2
    have away : ¬a.s.activeKey c (a.s.g.block i) :=
      fun active=>off (read.trans (Book.fused active))
    exact ⟨old,away,read.trans ((plan.keyOther away _).mpr rfl)⟩
  have freshItem : i=t ∨ i=b := item
  rcases freshItem with rfl|rfl
  · exact False.elim (off (a.s.stemKey c _ _).1)
  exact False.elim (off (a.s.stemKey c _ _).2)

include plan fresh in
theorem untouched (old : i∈a.shelf.axes) (off : ¬a.s.activeKey c (a.s.g.block i)) :
    (a.clip c t b).s.g.block i=a.s.g.block i ∧
    (a.clip c t b).s.g.role i=a.s.g.role i ∧
    (a.clip c t b).s.g.pos i=a.s.g.pos i ∧
    (a.clip c t b).s.prev (a.s.g.block i)=a.s.prev (a.s.g.block i) ∧
    ((a.clip c t b).s.candidate i=true ↔ a.s.candidate i=true) ∧
    Response.fuse.next a c b mark (a.s.g.block i)=mark (a.s.g.block i) := by
  have ne : i≠t ∧ i≠b := ForestLine.Executable.Shelf.freed fresh old
  refine ⟨(Book.oldAxis fresh old).2.trans ((plan.keyOther off i).mpr rfl),?_,
    Desk.sideKept fresh old,ite_eq_right (plan.away off),?_,?_⟩
  · change (a.s.fold c t b).g.role i=a.s.g.role i
    simp only [Book.fold,ite_eq_right (show ¬(i=t ∨ i=b) from _root_.not_or.mpr ne),ite_eq_right off]
  · rw [show (a.clip c t b).s=(a.s.fold c t b) from rfl,plan.named ne.2]
    exact ⟨fun on=>on.elim (fun yes=>False.elim (off yes.2.1)) And.left,
      fun yes=>.inr ⟨yes,off⟩⟩
  simp only [Response.next,ite_eq_right (plan.away off),ite_eq_right off]

include plan fresh in
theorem support (m : i∈(a.clip c t b).shelf.axes) :
    area a c t i=true ↔ (a.clip c t b).s.g.block i=a.s.tipKey c ∧ i≠b := by
  rcases ForestLine.Executable.Shelf.axisRead.mp m with old|⟨_,freshItem⟩
  · have ne : i≠t ∧ i≠b := ForestLine.Executable.Shelf.freed fresh old
    constructor
    · intro yes
      have act := ((_root_.of_decide_eq_true yes).resolve_left ne.1).2
      exact ⟨(Book.oldAxis fresh old).2.trans (Book.fused act),ne.2⟩
    rintro ⟨same,_⟩
    apply _root_.decide_eq_true
    refine .inr ⟨old,?_⟩
    apply Classical.byContradiction
    intro off
    exact plan.away off ((untouched (mark:=fun _=>none) fresh plan old off).1.symm.trans same)
  rcases (show i=t ∨ i=b from freshItem) with eq|eq
  · subst i;exact iff_of_true (atTip _ _ _) ⟨(a.s.stemKey c t b).1,fresh.2.2⟩
  subst i;simp [atBud fresh]

include plan fresh in
theorem past (off : ¬a.s.activeKey c k) (mi : i∈(a.clip c t b).shelf.axes) :
    (a.clip c t b).s.g.block i=k ↔ i∈a.shelf.axes ∧ a.s.g.block i=k := by
  constructor
  · intro key
    obtain ⟨old,_,held⟩ := outside fresh plan mi (key.symm ▸ plan.away off)
    exact ⟨old,held.symm.trans key⟩
  rintro ⟨old,key⟩
  exact (Book.oldAxis fresh old).2.trans ((plan.keyOther off _).mpr key)

include plan fresh in
theorem raised (v : a.LiveState sc) (m : i∈(a.clip c t b).shelf.axes)
    (center : (a.clip c t b).s.g.block i=a.s.tipKey c) (ne : i≠b)
    (visible : (a.clip c t b).s.candidate i=true ∨ (a.clip c t b).s.g.role i=.idle) :
    (a.clip c t b).s.g.role i=.plus := by
  rcases visible with live|idle
  · apply (plan.plus v.book i).mpr
    rcases (plan.named ne).mp live with kept|⟨old,away⟩
    · exact .inl kept
    have eq := (untouched (mark:=fun _=>none) fresh plan (v.bound _ old) away).1
    exact False.elim (plan.away away (eq.symm.trans center))
  obtain ⟨_,_,away,held⟩ := Desk.LiveState.idleOrigin fresh m idle
  exact False.elim (plan.away away (held.symm.trans center))

include stem in
omit [Field F] [IntModule P] [LE P] in
theorem put (mark : Nat→Option Nat) (b : Nat) :
    Response.fuse.next a c b mark (a.s.tipKey c)=some b := by
  simp only [Response.next,↓reduceIte,stem,Option.map_some]

include plan in
omit [Field F] [LE P] in
theorem retained (off : ¬a.s.activeKey c k) (mark : Nat→Option Nat) :
    Response.fuse.next a c b mark k=mark k := by
  simp only [Response.next,ite_eq_right (plan.away off),ite_eq_right off]

#print axioms outside
#print axioms untouched
#print axioms support
#print axioms raised
end Band
end Exit
end PortChart
