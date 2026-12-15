import PortChartMotionBand

/-! The coverage, exceptional stem, and exposed-role properties are hereditary through every actual normal fold. Old owner pairs become interior owners without disappearing or creating spurious visible marks. -/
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

include stem in
omit [Field F] [LE P] [IntModule P] in
theorem markRead (m : Response.fuse.next a c b mark k=some d) :
    (k=a.s.tipKey c ∧ d=b) ∨ (¬a.s.activeKey c k ∧ mark k=some d) := by
  by_cases e : k=a.s.tipKey c
  · subst k;exact .inl ⟨rfl,Option.some.inj (m.symm.trans (put stem mark b))⟩
  rw [Response.next,ite_eq_right e] at m
  split at m
  · contradiction
  next off => exact .inr ⟨off,m⟩

include fresh plan stem in
theorem forward (h : Network u a mark w) (f : Forward a mark) :
    Forward (a.clip c t b) (Response.fuse.next a c b mark) := by
  intro k d key
  rcases markRead stem key with ⟨_,rfl⟩|⟨off,m⟩
  · simp [Desk.clip,Book.fold]
  obtain ⟨live,eq,_⟩ := h.marks _ _ m
  exact (untouched (mark:=mark) fresh plan live (eq.symm ▸ off)).2.1.trans (f k _ m)

include fresh plan stem in
theorem active (h : Network u a mark w) (z : Ports a mark w) (state : a.LiveState sc)
    (m : Response.fuse.next a c b mark k=some d) (mi : i∈(a.clip c t b).shelf.axes)
    (ik : (a.clip c t b).s.g.block i=k) (ne : i≠d)
    (seen : (a.clip c t b).s.candidate i=true ∨ (a.clip c t b).s.g.role i=.idle) :
    (a.clip c t b).s.g.role i=reverseRole ((a.clip c t b).s.g.role d) := by
  rcases markRead stem m with ⟨eq,db⟩|⟨off,u₀⟩
  · subst d
    rw [raised fresh plan state mi (ik.trans eq) ne seen]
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
theorem covered (h : Network u a mark w) (z : Ports a mark w) (m : k∈w.cs) :
    ∃ d,Response.fuse.next a c b mark
      ((a.clip c t b).s.g.block (w.link k).1)=some d := by
  have mi := (h.axes m).1
  by_cases inKey : a.s.activeKey c (a.s.g.block (w.link k).1)
  · have center : (a.clip c t b).s.g.block (w.link k).1=a.s.tipKey c :=
      (Book.oldAxis fresh mi).2.trans (Book.fused inKey)
    rw [center];exact ⟨b,put stem mark b⟩
  obtain ⟨d,key⟩ := z.cover _ m
  rw [(untouched (mark:=mark) fresh plan mi inKey).1,retained plan inKey]
  exact ⟨d,key⟩

include fresh plan stem in
theorem attached (h : Network u a mark w) (z : Ports a mark w) (state : a.LiveState sc)
    (free : l∉w.cs) (p : Nat→Lex P) :
    Ports (a.clip c t b) (Response.fuse.next a c b mark)
      (w.attach l (area a c t) (joint a t b r) p) := by
  let out := w.attach l (area a c t) (joint a t b r) p
  have topLink : out.link l=joint a t b r := ite_eq_left rfl
  have topSet : out.sets l=area a c t := ite_eq_left rfl
  change Ports _ _ out
  refine ⟨?_,?_,fun _ _ m _ mi eq ne visible=>active fresh plan stem h z state m mi eq ne visible⟩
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
theorem folded (h : Network u a mark w) (z : Ports a mark w) (state : a.LiveState sc) :
    Ports (a.clip c t b) (Response.fuse.next a c b mark) (w.folder a c t b) := by
  unfold Books.folder
  rw [stem]
  exact attached fresh plan stem h z state (fun m=>Nat.lt_irrefl _ (Desk.spareGt m)) _

#print axioms forward
#print axioms folded
end Band
end Exit
end PortChart
