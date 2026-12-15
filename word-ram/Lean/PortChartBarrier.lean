import PortChartCabinet

/-!
# Equal-time collision exclusion survives any number of fresh activations

A contraction leaves two old senders of opposite heights. If now
distinct-block, their entry is gone. If same-block, every possible
contact with the parent was cleared. Either obstruction stays true
when more idle units are discovered before the next positive move.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

variable {r t b : Nat} {c : Cutout} [Field F] [IntModule P] [LE P] {sc : Scalars P}

structure FenceAt (a : Desk F P) (x y : Nat) : Prop where
  left : a.s.g.role x=.plus
  right : a.s.g.role y=.plus
  equal : a.s.g.h x+a.s.g.h y=0
  same : a.s.g.block x=a.s.g.block y → ∀ r,a.s.prev (a.s.g.block x)=some r →
    ∀ i,a.s.g.role i=.plus → a.s.g.block i=a.s.g.block x → ¬Touch a.shelf.M r i
  diff : a.s.g.block x≠a.s.g.block y → ¬ Touch a.shelf.M x y

def Fence (a : Desk F P) : Prop := ∃ x y,FenceAt a x y

namespace FenceAt

theorem wake (q : FenceAt a x y) (v : a.LiveState sc) (m : j∈a.shelf.axes)
    (idle : a.s.g.role j=.idle) (i : Nat) (p : Roster) :
    FenceAt (a.wake p i j) x y := by
  have kx := v.idle _ m idle _ q.left
  have ky := v.idle _ m idle _ q.right
  have off := Desk.Discovery.off (p:=p) (x:=i) kx
  refine ⟨off.1.trans q.left,(Desk.Discovery.off (p:=p) (x:=i) ky).1.trans q.right,
    q.equal,?_,q.diff⟩
  intro eq r pr z live key
  have kz : a.s.g.block z≠a.s.g.block j := fun e=>kx (key.symm.trans e)
  have old := (Desk.Discovery.off (p:=p) (x:=i) kz).1.symm.trans live
  exact q.same eq r (off.2.2.1.symm.trans pr) z old key

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem calm (q : FenceAt a x y) (v : a.LiveState sc) : a.s.Calm a.shelf.M := by
  intro i j si sj ne eq
  have e := eq.trans q.equal.symm
  by_cases same : a.s.g.block x=a.s.g.block y
  · apply v.book.sameUnit si sj q.left q.right ne same e
    intro r pr z good kz
    have no := q.same same r pr z good kz
    exact ⟨fun h => no h.symm,no⟩
  rcases v.book.uniquePair si sj q.left q.right ne same e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact q.diff same
  exact fun h=>q.diff same h.symm

variable [DecidableEq F] [DecidableEq P]
theorem folded (v : a.LiveState sc) (hit : a.meet=some (x,y))
    (f : Fork v.family x y c) (fr : a.shelf.Fresh (a.tag c t b)) :
    FenceAt (a.clip c t b) x y := by
  obtain ⟨str,e,_⟩ := v.found hit
  have plan := v.book.plan (b:=v.family) rfl rfl f (v.free fr)
  have cx := v.book.candidate str.2.1
  have cy := v.book.candidate str.2.2
  refine ⟨plan.retained v.book str.2.1,plan.retained v.book str.2.2,?_,?_,?_⟩
  · change (a.s.fold c t b).g.h x+(a.s.fold c t b).g.h y=0
    rw [plan.oldHeight cx,plan.oldHeight cy,e]
  · intro same r pr z live key
    have kx : (a.s.fold c t b).g.block x = a.s.tipKey c := by
      change (a.s.fold c t b).g.block x=(a.s.fold c t b).g.block y at same
      rw [plan.oldKey cx,plan.oldKey cy] at same
      rw [plan.oldKey cx]
      by_cases hx : a.s.g.block x∈c.keys a.s.g.block
      · exact Book.fused hx
      by_cases hy : a.s.g.block y∈c.keys a.s.g.block
      · exact same.trans (Book.fused hy)
      exact False.elim (str.1 (by simpa only [Cutout.fuse,ite_eq_right hx,ite_eq_right hy] using same))
    have k : (a.s.fold c t b).g.block z=a.s.tipKey c := key.trans kx
    have good := (plan.atLeader v.book z).mp ⟨live,k⟩
    change (a.s.fold c t b).prev ((a.s.fold c t b).g.block x) = some r at pr
    rw [kx] at pr
    have stem : a.s.before c=some r := by simpa only [Book.fold,↓reduceIte] using pr
    exact v.cleared (u:=v.family) rfl f fr stem good.2.1 (v.bound _ good.1)
  intro neq
  change (a.s.fold c t b).g.block x ≠ (a.s.fold c t b).g.block y at neq
  rw [plan.oldKey cx,plan.oldKey cy] at neq
  rcases f.outlets str.1 with ⟨kx,ky⟩|⟨kx,stem⟩|⟨ky,stem⟩
  · exact False.elim (neq ((Book.fused kx).trans (Book.fused ky).symm))
  · exact fun z=>v.cleared (u:=v.family) rfl f fr stem kx (v.bound _ cx) z.symm
  exact v.cleared (u:=v.family) rfl f fr stem ky (v.bound _ cy)

#print axioms wake
#print axioms calm
#print axioms folded
end FenceAt

/-- Either the old cut has strictly positive price, or it is the sole
newly exposed kind of zero cut: it owns the current mark and the
clock is fenced against every further collision. -/
def Season (s : Frontline F P) (w : Books P) : Prop :=
  ∀ k∈w.cs,0<w.q k ∨ (Fence s.desk ∧
    ∃ b,s.mark (s.desk.s.g.block (w.link k).1)=some b ∧ (b=(w.link k).1 ∨ b=(w.link k).2))

def Books.paidAll (w : Books P) := ∀ k∈w.cs, 0<w.q k

namespace Season
variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq P] [DecidableEq F] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem fromPaid (all : w.paidAll) : Season s w := fun k m=>Or.inl (all k m)

omit [DecidableEq P] [DecidableEq F] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem wake (h : Season s w) (v : s.desk.LiveState sc) (m : j∈s.desk.shelf.axes)
    (idle : s.desk.s.g.role j=.idle) (i : Nat) : Season (s.rising i j) w := by
  intro k mk
  rcases h k mk with paid|⟨⟨x,y,q⟩,rest⟩
  · exact Or.inl paid
  exact Or.inr ⟨⟨x,y,q.wake v m idle i (s.pool j)⟩,rest⟩

theorem atMeet (h : Season s w) (v : s.desk.LiveState sc) (hit : s.desk.meet=some (i,j)) :
    w.paidAll := by
  intro k m
  apply (h _ m).resolve_right
  rintro ⟨⟨x,y,q⟩,_⟩
  rw [v.exactMeet.mpr (q.calm v)] at hit
  contradiction

theorem grow (v : a.LiveState sc) (hit : a.meet=some (x,y))
    (f : Fork v.family x y c) (fr : a.shelf.Fresh (a.tag c t b))
    (st : a.s.before c=some r) (all : w.paidAll) (pool : Nat → Roster) :
    Season ⟨a.clip c t b,Desk.Response.fuse.next a c b mark,pool⟩ (w.folder a c t b) := by
  unfold Books.folder
  dsimp only
  rw [st]
  let p := install w.p a.s.g.h (a.tag c t b)
  let W := w.attach (Desk.spare w.cs) (area a c t) (joint a t b r) p
  intro k mk
  rcases List.mem_cons.mp mk with eq|old
  · subst k
    refine Or.inr ⟨⟨x,y,FenceAt.folded v hit f fr⟩,b,?_⟩
    change Desk.Response.fuse.next a c b mark
      ((a.s.fold c t b).g.block (W.link (Desk.spare w.cs)).1)=some b ∧ _
    have new : W.link (Desk.spare w.cs)=joint a t b r := ite_eq_left rfl
    change _ ∧ (b=(W.link (Desk.spare w.cs)).1 ∨ b=(W.link (Desk.spare w.cs)).2)
    rw [new]
    have present := Band.put (a:=a) (c:=c) st mark b
    have lk := a.s.stemKey c t b
    unfold joint
    split <;> simp only [lk.1,lk.2,present,or_true,true_or,and_self]
  left
  have free : Desk.spare w.cs∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
  change 0 < W.q k
  rw [show W.q k=w.q k from (Books.atOld free old).2.2]
  exact all k old

variable [DecidableLE P]
  (old : Season s w) (g : Station sc u s w)
include old g

theorem clip (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    Season (s.fuseAt i j t b) (w.fuse s i j t b) := by
  let c := s.desk.indexedFork i j
  have v := g.armed.ready.live
  have f := v.forkRead hit same
  have paid := old.atMeet v hit
  obtain ⟨r,st⟩ := g.plain.normal v f (v.found hit).2.2
  change Season ⟨(s.desk.route s.mark c).apply s.desk c t b,
      (s.desk.route s.mark c).next s.desk c b s.mark,s.pool⟩
    (w.respond s.desk c t b (s.desk.route s.mark c))
  cases s.desk.route s.mark c with
  | fuse => exact grow v hit f fr st paid s.pool
  | _ => exact fromPaid paid

theorem next {z : Frontline F P} (e : s.next=some z) : Season z (w.next s) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst z
      have v := g.armed.ready.live
      obtain ⟨_,_,idle,_,hit⟩ := v.discovered q
      exact old.wake v (Shelf.places v.sparse hit).2 idle _
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact old.clip g m same (s.desk.fresh _)
    simp [same] at e

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem shifted {δ : Lex P} (fw : Forward s.desk s.mark) (pos : 0<δ) :
    (w.tick s.desk s.mark δ).paidAll := by
  intro k m
  change k∈w.cs at m
  have now := g.escrow.ledger.nonneg _ m
  obtain ⟨b,hb⟩ := g.ports.cover k m
  have role := fw _ _ hb
  have eq : s.desk.s.g.block (w.link k).1=s.desk.s.g.block (w.link k).2 := g.escrow.inner _ m
  have clean := old k m
  change 0<w.q k+ (velocity s.desk s.mark δ (w.link k).1+
    velocity s.desk s.mark δ (w.link k).2)
  simp only [velocity,←eq,hb,role,move]
  split <;> split <;> grind

omit g in
theorem journey {z : Frontline F P} {v : Books P} (fw : Forward s.desk s.mark)
    (h : Journey sc u s w z v) : Season z v := by
  induction h with
  | refl => exact old
  | zero base e => exact old.next base e
  | move base _ _ pos => exact fromPaid (old.shifted base fw pos)
  | trans l _ ih ir => exact ir (ih old fw) (l.forward fw)

#print axioms fromPaid
#print axioms wake
#print axioms atMeet
#print axioms grow
#print axioms clip
#print axioms next
#print axioms shifted
#print axioms journey
end Season
end PortChart.Exit
