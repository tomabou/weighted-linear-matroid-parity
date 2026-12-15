import PortChartMotionOwner

/-! The only roots outside the fold stay two-element roots with one silent endpoint. An alleged new exterior link at that endpoint has an actual old predecessor, and an alleged interior one is unchanged outside the active keys. -/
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
omit [DecidableLE P]

variable (state : a.LiveState sc) (after : (a.clip c t b).LiveState sc)
  (z : Plain u a mark)

include plan fresh state after in
omit [DecidableEq F] in
theorem silent {v : ParityUnits.Units a.s.g Nat} (prev : v.prev=a.s.prev) (f : Fork v i j c)
    (old : k∈a.shelf.axes) (off : ¬a.s.activeKey c (a.s.g.block k)) (quiet : Silent a k) :
    Silent (a.clip c t b) k := by
  intro l hit
  have oldKey := (untouched (mark:=fun _=>none) fresh plan old off).1
  by_cases eq : (a.clip c t b).s.g.block k=(a.clip c t b).s.g.block l
  · have ml := (ForestLine.Executable.Shelf.places after.sparse hit).2
    obtain ⟨ol,lk⟩ := (past fresh plan off ml).mp (eq.symm.trans oldKey)
    have free : (a.tag c t b).inside k=false :=
      Bool.eq_false_iff.mpr (fun on=>off ((ForestLine.Executable.Shelf.inside fresh old).mp on))
    have empty : (a.tag c t b).inside l=false :=
      Bool.eq_false_iff.mpr (fun on=>off (lk ▸ (ForestLine.Executable.Shelf.inside fresh ol).mp on))
    exact quiet _ (ForestLine.Executable.Shelf.behind fresh old ol free empty hit)
  obtain ⟨_,nz,_⟩ := Protection.origin fresh state hit eq prev f old
  exact quiet _ nz

include fresh plan stem z after in
omit [DecidableEq F] in
theorem noRoots (plus : (a.clip c t b).s.g.role i=.plus)
    (pr : (a.clip c t b).s.prev ((a.clip c t b).s.g.block i)=none) :
    Response.fuse.next a c b mark ((a.clip c t b).s.g.block i)=none := by
  have non : (a.clip c t b).s.g.block i≠a.s.tipKey c := by
    intro eq
    rw [eq] at pr
    change (a.s.fold c t b).prev (a.s.tipKey c)=none at pr
    simp only [Book.fold,↓reduceIte,stem] at pr
    contradiction
  obtain ⟨mi,off,eq⟩ := outside fresh plan (after.live plus) non
  have old := untouched (mark:=mark) fresh plan mi off
  rw [eq,old.2.2.2.2.2]
  rw [eq,old.2.2.2.1] at pr
  exact z.root _ (old.2.1.symm.trans plus) pr

include fresh plan stem z in
theorem pairOnly (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (m : i∈(a.clip c t b).shelf.axes)
    (key : Response.fuse.next a c b mark ((a.clip c t b).s.g.block i)=none) :
    ∃ e∈graph u,∀ j∈(a.clip c t b).shelf.axes,
      (a.clip c t b).s.g.block j=(a.clip c t b).s.g.block i ↔ j=e.1 ∨ j=e.2 := by
  have non : (a.clip c t b).s.g.block i≠a.s.tipKey c := by
    intro eq;rw [eq,put stem] at key;contradiction
  obtain ⟨mi,off,eq⟩ := outside fresh plan m non
  rw [eq,retained plan off] at key
  obtain ⟨e,me,both⟩ := z.tiny _ mi key
  refine ⟨e,me,?_⟩
  intro j mj
  rw [eq,past fresh plan off mj]
  constructor
  · rintro ⟨old,held⟩;exact (both _ old).mp held
  intro side
  obtain ⟨a₁,a₂⟩ := bothEnds me
  have old : j∈a.shelf.axes := by
    have real : j∈ends (graph u) := side.elim (fun h=>h.symm ▸ a₁) (fun h=>h.symm ▸ a₂)
    exact Desk.realAxis (g.part.mem_iff.mp real)
  exact ⟨old,(both _ old).mpr side⟩

include fresh plan stem z state after in
theorem plain {v : ParityUnits.Units a.s.g Nat} (prev : v.prev=a.s.prev) (f : Fork v i j c)
    (h : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u))) :
    Plain u (a.clip c t b) (Response.fuse.next a c b mark) := by
  refine ⟨fun _=>noRoots fresh plan stem after z,fun _=>pairOnly fresh plan stem z g,?_⟩
  intro e m key
  obtain ⟨x,y,_⟩ := h.realAxes g m
  have mx : e.1∈(a.clip c t b).shelf.axes := ForestLine.Executable.Shelf.axisRead.mpr (.inl x)
  have non : (a.clip c t b).s.g.block e.1≠a.s.tipKey c := by
    intro eq;rw [eq,put stem] at key;contradiction
  obtain ⟨_,off,eq⟩ := outside fresh plan mx non
  have ext := (show ¬a.s.activeKey c (a.s.g.block e.2) from h.whole e m ▸ off)
  rw [eq,retained plan off] at key
  have left := untouched (mark:=mark) fresh plan x off
  have right := untouched (mark:=mark) fresh plan y ext
  unfold Tandem
  rw [left.2.1,right.2.1,left.2.2.1,right.2.2.1,eq,left.2.2.2.1]
  exact (z.align _ m key).imp_right (fun ⟨opp,plus,also,pr,q⟩=>
    ⟨opp,plus,also,pr,silent fresh plan state after prev f y ext q⟩)

#print axioms silent
#print axioms plain
end Band
end Exit
end PortChart
