import BoardLatchShield
/-!
Specialization of the fold laws for the determinant corner.
The stronger exclusion of all gate contacts is not presumed.
-/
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
theorem looseRaised (v : a.Unsealed sc) (m : i∈(a.clip c t b).shelf.axes)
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


include fresh plan stem in
theorem looseActive (h : Network u a mark w) (z : Ports a mark w) (state : a.Unsealed sc)
    (m : Response.fuse.next a c b mark k=some d) (mi : i∈(a.clip c t b).shelf.axes)
    (ik : (a.clip c t b).s.g.block i=k) (ne : i≠d)
    (seen : (a.clip c t b).s.candidate i=true ∨ (a.clip c t b).s.g.role i=.idle) :
    (a.clip c t b).s.g.role i=reverseRole ((a.clip c t b).s.g.role d) := by
  rcases markRead stem m with ⟨eq,db⟩|⟨off,u₀⟩
  · subst d
    rw [looseRaised fresh plan state mi (ik.trans eq) ne seen]
    simp [Desk.clip,Book.fold,reverseRole]
  obtain ⟨live,eq⟩ := (past fresh plan off mi).mp ik
  obtain ⟨md,kd,_⟩ := h.marks _ _ u₀
  have held := untouched (mark:=mark) fresh plan live (eq.symm ▸ off)
  have hold := untouched (mark:=mark) fresh plan md (kd.symm ▸ off)
  have prior : a.s.candidate i=true ∨ a.s.g.role i=.idle :=
    seen.imp held.2.2.2.2.1.mp (fun e=>held.2.1.symm.trans e)
  rw [held.2.1,hold.2.1]
  exact z.sweep _ _ u₀ _ live eq ne prior

include fresh plan stem in
theorem looseAttached (h : Network u a mark w) (z : Ports a mark w) (state : a.Unsealed sc)
    (free : l∉w.cs) (p : Nat→Lex P) :
    Ports (a.clip c t b) (Response.fuse.next a c b mark)
      (w.attach l (area a c t) (joint a t b r) p) := by
  let out := w.attach l (area a c t) (joint a t b r) p
  have topLink : out.link l=joint a t b r := ite_eq_left rfl
  have topSet : out.sets l=area a c t := ite_eq_left rfl
  change Ports _ _ out
  refine ⟨?_,?_,fun _ _ m _ mi eq ne visible=>looseActive fresh plan stem h z state m mi eq ne visible⟩
  · intro k m
    rcases List.mem_cons.mp m with e|m
    · subst k
      rw [topLink]
      refine ⟨b,?_⟩
      unfold joint
      split
      · change Response.fuse.next a c b mark ((a.clip c t b).s.g.block t)=some b
        rw [show (a.clip c t b).s.g.block t=a.s.tipKey c from (a.s.stemKey c t b).1]
        exact put stem mark b
      change Response.fuse.next a c b mark ((a.clip c t b).s.g.block b)=some b
      rw [show (a.clip c t b).s.g.block b=a.s.tipKey c from (a.s.stemKey c t b).2]
      exact put stem mark b
    have key : out.link k=w.link k := (Books.atOld free m).1
    rw [key];exact covered fresh plan stem h z m
  intro k d issued
  rcases markRead stem issued with ⟨cent,db⟩|⟨off,key⟩
  · subst k;subst d
    refine ⟨l,List.mem_cons_self,?_,?_⟩
    · rw [topLink];unfold joint;split <;> simp
    rw [topSet];exact fun _ mi=>support fresh plan mi
  obtain ⟨q,m,edge,flag⟩ := z.top k d key
  have keyLink : out.link q=w.link q := (Books.atOld free m).1
  have keySet : out.sets q=w.sets q := (Books.atOld free m).2.1
  refine ⟨q,List.mem_cons_of_mem _ m,by rw [keyLink];exact edge,?_⟩
  intro i mi
  rw [keySet,past fresh plan off mi]
  constructor
  · intro on
    have old := h.loc.scope q m _ on
    have eq := (flag _ old).mp on
    exact ⟨⟨old,eq.1⟩,eq.2⟩
  rintro ⟨⟨old,eq⟩,ne⟩
  exact (flag _ old).mpr ⟨eq,ne⟩

include fresh plan stem in
theorem looseFolded (h : Network u a mark w) (z : Ports a mark w) (state : a.Unsealed sc) :
    Ports (a.clip c t b) (Response.fuse.next a c b mark) (w.folder a c t b) := by
  unfold Books.folder
  rw [stem]
  exact looseAttached fresh plan stem h z state (fun m=>Nat.lt_irrefl _ (Desk.spareGt m)) _

#print axioms looseFolded
end Band
end Exit
end PortChart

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

variable (state : a.Unsealed sc) (after : (a.clip c t b).LiveState sc)
  (z : Plain u a mark)

include plan fresh state after in
omit [DecidableEq F] in
theorem looseSilent {v : ParityUnits.Units a.s.g Nat} (prev : v.prev=a.s.prev) (f : Fork v i j c)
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
  obtain ⟨_,nz,_⟩ := Protection.looseOrigin fresh state hit eq prev f old
  exact quiet _ nz

include fresh plan stem z state after in
theorem loosePlain {v : ParityUnits.Units a.s.g Nat} (prev : v.prev=a.s.prev) (f : Fork v i j c)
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
    ⟨opp,plus,also,pr,looseSilent fresh plan state after prev f y ext q⟩)

#print axioms looseSilent
#print axioms loosePlain
end Band
end Exit
end PortChart
