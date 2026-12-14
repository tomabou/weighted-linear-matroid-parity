import PortChartContactPay
import PortChartOldCross
import PortChartOldPay
import PortChartCutPrice

set_option linter.unusedSectionVars false

/-!
# Signed, traversal-independent Cross transport

The contact proofs below use the same cut, table and gauge operations
as the forward-only development but need no forward traversal witness.
-/

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR
open ForestLine.Executable
open PortChart.Exit.Reopen (cabin bud)
open PortChart.Exit.Reopen.Gauge (exposed)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {sc : Scalars P} {h : Harvest F P} {k : Nat}

theorem Harvest.Contact.onShelf (a : h.Contact sc u) :
    h.sites ⊆ h.front.desk.shelf.axes := by
  have e := a.phase.base.escrow
  have r := a.phase.base.armed.ready
  have loc := e.window r.live a.cards.openEdges
  have sub := r.live.onShelf loc a.cards.ports a.collision a.distinct
  intro i m
  exact sub ((a.exact.2.2.1.mem_iff).mpr m)

theorem Harvest.Contact.oldMatch (a : h.Contact sc u) :
    Match (h.ledger.wires h.front.desk) (fun i=>i∈h.sites) h.board.matching :=
  (h.ledger.sameMatching a.onShelf h.board.matching).mpr a.originalMatch

theorem Harvest.Contact.crossing (a : h.Contact sc u) (m : k∈h.board.new) :
    ∃ y, h.crossSite k y ∧ ∀ z, h.crossSite k z → z=y := by
  let H := h.ledger
  have hmarked := a.visitedFee m
  have kc : k∈H.cs := hmarked.1
  have fee : 0<H.q k := hmarked.2.1
  have odd : pop (H.sets k) h.sites%2=1 := by
    exact (congrArg (fun n : Nat=>n%2) (h.ledger.zonesPop a.onShelf k)).symm.trans hmarked.2.2
  obtain ⟨y,hy,inside,external⟩ :=
    ParityAgenda.exists_cross (H.sets k) a.exact.2.2.2.1 a.oldMatch odd
  refine ⟨y,⟨hy,inside,Bool.eq_false_iff.mpr external⟩,?_⟩
  intro i q
  exact a.oldMatch.tight _ ⟨k,kc,fee,rfl⟩ i y
    ⟨q.1,q.2.1,fun e=>Bool.false_ne_true (q.2.2.symm.trans e)⟩ ⟨hy,inside,external⟩

theorem Harvest.Contact.crossWire (a : h.Contact sc u) {y : Nat} (x : h.crossSite k y) :
    y∈h.walk ∧ h.board.matching y∈h.walk ∧
      ForestLine.Touch h.front.desk.shelf.M y (h.board.matching y) ∧
      sep h.ledger.sets h.ledger.q h.ledger.cs y (h.board.matching y) =
        h.ledger.p y+h.ledger.p (h.board.matching y) := by
  have inWalk (j : Nat) : j∈h.walk ↔ j∈h.sites := a.exact.2.2.1.mem_iff
  have q := a.oldMatch.edge y x.1
  exact ⟨(inWalk y).mpr x.1,(inWalk (h.board.matching y)).mpr (a.oldMatch.maps y x.1),q.1,q.2⟩

theorem Harvest.Contact.crossExposed (a : h.Contact sc u) {y : Nat}
    (x : h.crossSite k y) (n : h.board.matching y≠bud h.ledger k) :
    exposed h.front.desk.shelf h.ledger k y := by
  refine ⟨h.board.matching y,?_,(a.crossWire x).2.2.1⟩
  simp [cabin,x.2.2,n]

end PortChart.Exit

namespace PortChart.Exit.OldCross
open Lean.Grind ParityCode ParityPrice ParityBud
open ParityShieldDet (Uses)
open ForestLine.Executable
open ParityConnectGate (Below)
open PortChart.Exit.Reopen (tip bud)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {sc : Scalars P} {h : Harvest F P}
  {k l i j : Nat}

theorem edgeUseContact (a : h.Contact sc u) : Uses h.board.M h.board.X h.board.Y (edges h) :=
  pairs (List.nodup_append.mp a.exact.2.2.2.1).1
    (List.nodup_append.mp a.exact.2.2.2.1).2.1 a.exact.2.2.2.2.2.1

theorem edgeEndsContact (a : h.Contact sc u) {e : Nat×Nat} (m : e∈edges h) :
    e.1∈h.sites ∧ e.2∈h.sites ∧ h.board.matching e.1=e.2 ∧ h.board.matching e.2=e.1 := by
  obtain ⟨i,inX,rfl⟩ := List.mem_map.mp m
  have pp := a.exact.2.2.2.2.2.1.row i inX
  exact ⟨List.mem_append_left _ inX,List.mem_append_right _ pp.1,rfl,pp.2.1⟩

theorem edgeTightContact (a : h.Contact sc u) {e : Nat×Nat} (m : e∈edges h) :
    sep h.ledger.sets h.ledger.q h.ledger.cs e.1 e.2=h.ledger.p e.1+h.ledger.p e.2 := by
  obtain ⟨left,right,mate,_⟩ := edgeEndsContact a m
  have z := (a.oldMatch.edge _ left).2
  rwa [mate] at z

theorem ownSidesContact (a : h.Contact sc u) (m : k∈h.ledger.cs) :
    h.ledger.sets k (tip h.ledger k)=true ∧ h.ledger.sets k (bud h.ledger k)=false ∧
      h.ledger.p (tip h.ledger k)+h.ledger.p (bud h.ledger k)=h.ledger.q k := by
  have n := (a.phase.base.escrow.own _ m _ m).mpr rfl
  have q := a.phase.base.escrow.due k m
  unfold tip bud
  cases e : h.ledger.sets k (h.ledger.link k).1 <;> cases f : h.ledger.sets k (h.ledger.link k).2 <;>
    simp [e,f] at n ⊢ <;> grind

theorem twinSameContact (a : h.Contact sc u) (m : k∈h.ledger.cs) (n : l∈h.ledger.cs) (diff : k≠l) :
    h.ledger.sets k (tip h.ledger l)=h.ledger.sets k (bud h.ledger l) := by
  have all := (a.phase.base.escrow.own _ m _ n).mp
  have eq : h.ledger.sets k (h.ledger.link l).1=h.ledger.sets k (h.ledger.link l).2 :=
    Classical.byContradiction (fun off=>diff (all off))
  unfold tip bud
  split <;> first | exact eq | exact eq.symm

theorem edgeSideContact (a : h.Contact sc u) (m : k∈h.ledger.cs) (n : l∈h.ledger.cs)
    (same : h.ledger.sets k i=h.ledger.sets k j) (cross : h.ledger.sets l i≠h.ledger.sets l j) :
    fee h.ledger k l=(if h.ledger.sets k i then h.ledger.q l else 0) := by
  let H := h.ledger
  have lk : l≠k := fun e=>cross (e ▸ same)
  have ⟨inside,outside,_⟩ := ownSidesContact a n
  have eq := twinSameContact a m n (Ne.symm lk)
  rcases a.cards.shape.lam _ m _ n with sub|sub|dis
  · have no : H.sets k (tip H l)≠true := fun h=>Bool.false_ne_true (outside.symm.trans (sub _ (eq.symm ▸ h)))
    have neither : H.sets k i=false := by
      cases t : H.sets k i
      · rfl
      exact False.elim (cross ((sub _ t).trans (sub _ (same ▸ t)).symm))
    simp [fee,H,lk,no,neither]
  · have yes := sub _ inside
    have both : H.sets k i=true := by
      cases t : H.sets l i
      · have z : H.sets l j=true := by cases q : H.sets l j; exact (cross (t.trans q.symm)).elim; rfl
        exact same.trans (sub _ z)
      exact sub _ t
    simp [fee,H,lk,yes,both]
  have no : H.sets k (tip H l)=false := by
    cases q : H.sets k (tip H l)
    · rfl
    exact False.elim (Bool.false_ne_true ((inside.symm.trans (dis _ q)).symm))
  have neither : H.sets k i=false := by
    cases r : H.sets k i
    · rfl
    exact False.elim (cross ((dis _ r).trans (dis _ (same ▸ r)).symm))
  simp [fee,H,lk,no,neither]

end PortChart.Exit.OldCross

namespace PortChart.Exit.OldCross
open Lean.Grind ParityCode ParityPrice ParityBud
open ForestLine.Executable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {sc : Scalars P} {h : Harvest F P}
  {k : Nat}

theorem chooseInsideContact (a : h.Contact sc u) {e : Nat×Nat} (me : e∈edges h)
    (c : h.ledger.sets k e.1≠h.ledger.sets k e.2) :
    h.crossSite k (inside (h.ledger.sets k) e) := by
  obtain ⟨i,j,ij,ji⟩ := edgeEndsContact a me
  unfold inside
  by_cases l : h.ledger.sets k e.1=true
  · rw [ite_eq_left l]
    exact ⟨i,l,ij.symm ▸ Bool.eq_false_iff.mpr (fun m=>c (l.trans m.symm))⟩
  rw [ite_eq_right l]
  have r : h.ledger.sets k e.2=true := by
    cases v : h.ledger.sets k e.2
    · exact (c ((Bool.eq_false_iff.mpr l).trans v.symm)).elim
    · rfl
  exact ⟨j,r,ji.symm ▸ Bool.eq_false_iff.mpr l⟩

theorem edgeCrossSameContact (a : h.Contact sc u) {e f : Nat×Nat} (me : e∈edges h) (mf : f∈edges h)
    (_ce : h.ledger.sets k e.1≠h.ledger.sets k e.2)
    (_cf : h.ledger.sets k f.1≠h.ledger.sets k f.2)
    (eq : inside (h.ledger.sets k) e=inside (h.ledger.sets k) f) : e=f := by
  obtain ⟨_,_,ej,ei⟩ := edgeEndsContact a me
  obtain ⟨_,_,fj,fi⟩ := edgeEndsContact a mf
  have dis := (List.nodup_append.mp a.exact.2.2.2.1).2.2
  have io := (edgeUseContact a).2.1 e me
  have fo := (edgeUseContact a).2.1 f mf
  unfold inside at eq
  split at eq <;> split at eq
  · exact Prod.ext eq (ej.symm.trans ((congrArg h.board.matching eq).trans fj))
  · exact False.elim (dis _ io.1 _ fo.2 eq)
  · exact False.elim (dis _ fo.1 _ io.2 eq.symm)
  exact Prod.ext (ei.symm.trans ((congrArg h.board.matching eq).trans fi)) eq

theorem edgesNodupContact (a : h.Contact sc u) : (edges h).Nodup := by
  have nd := (List.nodup_append.mp a.exact.2.2.2.1).1
  unfold edges
  generalize h.board.X=X at nd ⊢
  induction X with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    obtain ⟨notmem,small⟩:=List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih small⟩
    rintro mem
    obtain ⟨j,hj,e⟩:=List.mem_map.mp mem
    have q : j=i := congrArg Prod.fst e
    exact notmem (q ▸ hj)

theorem crossListContact (a : h.Contact sc u) (m : k∈h.board.new) :
    ∃ e,
      (edges h).filter (fun e=>decide (h.ledger.sets k e.1≠h.ledger.sets k e.2))=[e] := by
  let S := h.ledger.sets k
  obtain ⟨y,cross,uniq⟩ := a.crossing m
  have covers := (edgeUseContact a).1.mem_iff (a:=y)
  obtain ⟨e,me,loc⟩ := ParityTight.ends_iff.mp (covers.mpr cross.1)
  obtain ⟨_,_,ei,ej⟩ := edgeEndsContact a me
  have yEnds : S e.1≠S e.2 := by
    rcases loc with rfl|rfl
    · have r : S e.2=false := ei ▸ cross.2.2
      have l : S e.1=true := cross.2.1
      rw [r,l];decide
    · have l : S e.1=false := ej ▸ cross.2.2
      have r : S e.2=true := cross.2.1
      rw [l,r];decide
  let xs := (edges h).filter (fun e=>decide (S e.1≠S e.2))
  have ex : e∈xs := List.mem_filter.mpr ⟨me,decide_eq_true yEnds⟩
  have all (f : Nat×Nat) (mf : f∈xs) : f=e := by
    obtain ⟨fe,fc⟩ := List.mem_filter.mp mf
    have q : h.ledger.sets k f.1≠h.ledger.sets k f.2 := _root_.of_decide_eq_true fc
    exact edgeCrossSameContact a fe me q yEnds ((uniq _ (chooseInsideContact a fe q)).trans (uniq _ (chooseInsideContact a me yEnds)).symm)
  have nd : xs.Nodup := List.filter_sublist.nodup (edgesNodupContact a)
  refine ⟨e,?_⟩
  change xs=[e]
  cases hs : xs with
  | nil => rw [hs] at ex;contradiction
  | cons f fs =>
    have hd : f=e := all f (hs.symm ▸ List.mem_cons_self)
    have n : f∉fs := (List.nodup_cons.mp (hs ▸ nd)).1
    have tl : fs=[] := by
      cases hs' : fs with
      | nil => rfl
      | cons q qs =>
        have qm : q∈fs := hs'.symm ▸ List.mem_cons_self
        have m : q∈xs := hs.symm ▸ List.mem_cons_of_mem _ qm
        have same : q=f := (all q m).trans hd.symm
        exact (n (same ▸ qm)).elim
    rw [hd,tl]

theorem countNewContact (a : h.Contact sc u) (m : k∈h.board.new) :
    ParityBud.crosses (h.ledger.sets k) (edges h)=1 := by
  obtain ⟨e,p⟩ := crossListContact a m
  rw [crosses_eq_length,p]
  rfl

end PortChart.Exit.OldCross

namespace PortChart.Exit.OldCross
open Lean.Grind ParityCode ParityPrice ParityBud
open ForestLine.Executable
open Reopen (tip bud)
open Reopen.Gauge.Spine (localPay masked)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {sc : Scalars P} {h : Harvest F P}
  {k l i j : Nat}

theorem edgeEqualContact (a : h.Contact sc u) (m : k∈h.ledger.cs)
    (same : h.ledger.sets k i=h.ledger.sets k j)
    (tight : sep h.ledger.sets h.ledger.q h.ledger.cs i j=h.ledger.p i+h.ledger.p j) :
    sep h.ledger.sets (fee h.ledger k) h.ledger.cs i j =
       localPay h.ledger k i+localPay h.ledger k j := by
  suffices ∀ bs : List Nat,bs⊆h.ledger.cs →
      sep h.ledger.sets (fee h.ledger k) bs i j =
        (if h.ledger.sets k i then sep h.ledger.sets h.ledger.q bs i j else 0) by
    rw [this _ (fun _ p=>p),tight,localPay,localPay,←same]
    split <;> grind
  intro bs
  induction bs with
  | nil => intro _;simp [sep]
  | cons l ls ih =>
    intro sub
    rw [sep,sep,ih (fun _ p=>sub (List.mem_cons_of_mem _ p))]
    by_cases c : h.ledger.sets l i=h.ledger.sets l j
    · simp only [ite_eq_left c]
      split <;> grind
    rw [ite_eq_right c,ite_eq_right c,edgeSideContact a m (sub List.mem_cons_self) same c]
    split <;> grind

theorem notVisitedContact (a : h.Contact sc u) (m : l∈h.ledger.cs) (off : l∉h.board.new) :
    ParityBud.crosses (h.ledger.sets l) (edges h)=0 := by
  have none : (h.ledger.link l).1∉h.walk := by
    intro on
    apply off
    change l∈h.ledger.cs.reverse.filter
      (fun k=>decide ((h.ledger.link k).1∈h.walk ∧ h.ledger.q k≠0))
    have pos := a.paid l m
    exact List.mem_filter.mpr ⟨List.mem_reverse.mpr m,decide_eq_true ⟨on,by
      intro eq; exact pos.2 (by rw [eq];exact Std.le_refl _)⟩⟩
  have outside (i : Nat) (j : i∈h.sites) : h.ledger.sets l i=false :=
    Bool.eq_false_iff.mpr (fun yes=>none ((a.visited l m).2 _ (a.exact.2.2.1.mem_iff.mpr j) yes))
  have empty : (edges h).filter (fun e=>decide (h.ledger.sets l e.1≠h.ledger.sets l e.2))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro e z
    obtain ⟨a,b,_,_⟩ := edgeEndsContact a z
    rw [outside _ a,outside _ b]
    decide
  rw [crosses_eq_length,empty];rfl

theorem sumFeesContact (a : h.Contact sc u) :
    cost (sep h.ledger.sets (fee h.ledger k) h.ledger.cs) (edges h) =
      price (fee h.ledger k) h.board.new := by
  let H := h.ledger
  let f := fee H k
  let P := fun i=>if i∈h.board.new then f i else 0
  suffices ∀ bs : List Nat,bs⊆H.cs→cost (sep H.sets f bs) (edges h)=price P bs by
    rw [this _ (fun _ m=>m)]
    change price P h.board.cs=_
    rw [←price_perm P a.annotation.all,ParityOptimal.price_append]
    have nd := List.nodup_append.mp (a.annotation.all.nodup_iff.mpr a.annotation.ids)
    have left : price P h.board.old = price (fun _ => (0:Lex _)) h.board.old := by
      apply priceAgree
      intro l ml
      exact ite_eq_right (fun z=>nd.2.2 l ml l z rfl)
    have right : price P h.board.new=price f h.board.new := by
      exact priceAgree _ _ (fun i m=>ite_eq_left m)
    rw [left,right]
    suffices ∀ xs : List Nat,price (fun _ => (0:Lex _)) xs=0 by
      rw [this];change (0:Lex _)+price f h.board.new=price f h.board.new;grind
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change (0:Lex _)+price (fun _=>0) xs=0
      rw [ih];grind
  intro bs
  induction bs with
  | nil => intro _;rw [cost_nil];rfl
  | cons l ls ih =>
    intro sub
    rw [cost_cons,ih (fun _ x=>sub (List.mem_cons_of_mem _ x))]
    have c := sub List.mem_cons_self
    change copies (f l) (ParityBud.crosses (H.sets l) (edges h)) + price P ls=P l+price P ls
    by_cases hit : l∈h.board.new
    · rw [countNewContact a hit,copies,copies]
      have z : P l=f l := ite_eq_left hit
      rw [z];grind
    rw [notVisitedContact a c hit,copies]
    have z : P l=0 := ite_eq_right hit
    rw [z]

theorem pairFeeContact (a : h.Contact sc u) (m : k∈h.ledger.cs) (n : l∈h.ledger.cs) :
    localPay h.ledger k (h.ledger.link l).1 + localPay h.ledger k (h.ledger.link l).2 =
      fee h.ledger k l+(if l=k then h.ledger.p (tip h.ledger k) else 0) := by
  let H := h.ledger
  have both : localPay H k (H.link l).1 + localPay H k (H.link l).2 =
      localPay H k (tip H l)+localPay H k (bud H l) := by
    unfold tip bud
    split <;> grind
  rw [both]
  by_cases eq : l=k
  · subst l
    obtain ⟨t,b,_⟩ := ownSidesContact a m
    simp only [localPay,ite_eq_left t,b,Bool.false_eq_true,ite_false,fee,ne_eq,not_true_eq_false,
      false_and,ite_eq_left rfl,H]
    grind
  have pair := twinSameContact a m n (Ne.symm eq)
  change localPay H k (tip H l)+localPay H k (bud H l) =
    fee H k l+(if l=k then H.p (tip H k) else 0)
  rw [ite_eq_right eq,fee,localPay,localPay,←pair]
  have due := (ownSidesContact a n).2.2
  cases z : H.sets k (tip H l) <;> simp [z,eq,due] <;> grind

theorem priceFeesContact (a : h.Contact sc u) (m : k∈h.board.new) :
    price (localPay h.ledger k) h.sites =
      price h.board.a (h.cutReal k)+price (fee h.ledger k) h.board.new+
        h.ledger.p (tip h.ledger k) := by
  let b := h.board
  let H := h.ledger
  let p := localPay H k
  have reorder := ParityPeel.swap b.R b.U b.Z b.W
  change price p ((b.R++b.U)++(b.Z++b.W))=_
  rw [price_perm _ reorder,ParityOptimal.price_append p (b.R++b.Z) (b.U++b.W)]
  have reals : price p (b.R++b.Z)=price b.a (h.cutReal k) := by
    rw [masked,Harvest.cutReal]
    have m : (b.R++b.Z).filter (H.sets k)=(b.R++b.Z).filter (b.zones k) :=
      List.filter_congr (fun _ p=> (a.realZone (a.selectedReal.mp p).1).symm)
    rw [m]
    rfl
  have dummies : price p b.U + price p b.W =
      price (fun l=>fee H k l+(if l=k then H.p (tip H k) else 0)) b.new := by
    rw [←price_perm _ a.usedSlots.1,←price_perm _ a.usedSlots.2]
    exact pricePairs _ _ _ _ (fun l ml=>pairFeeContact a (a.visitedFee m).1 (a.visitedFee ml).1)
  rw [reals,ParityOptimal.price_append p b.U b.W,AddCommMonoid.add_assoc,dummies]
  let z := H.p (tip H k)
  let f := fee H k
  have each : ∀ xs : List Nat,xs.Nodup →
      price (fun l=>f l+(if l=k then z else 0)) xs=
      price f xs+(if k∈xs then z else 0) := by
    intro xs
    induction xs with
    | nil => intro _;simp [price];grind
    | cons l ls ih =>
      intro nd
      have h := List.nodup_cons.mp nd
      change f l+(if l=k then z else 0)+price _ ls =
        f l+price f ls+(if k∈l::ls then z else 0)
      rw [ih h.2]
      by_cases eq : l=k
      · subst l
        rw [ite_eq_left rfl,ite_eq_right h.1,ite_eq_left List.mem_cons_self]
        grind
      simp only [ite_eq_right eq,List.mem_cons,or_iff_right (Ne.symm eq)]
      grind
  have nd := (List.nodup_append.mp (a.annotation.all.nodup_iff.mpr a.annotation.ids)).2.1
  have agg := each b.new nd
  rw [ite_eq_left m] at agg
  rw [agg]

end PortChart.Exit.OldCross

namespace PortChart.Exit.OldCross
open Lean.Grind ParityCode ParityPrice ParityBud
open ForestLine.Executable
open ParityShieldPort (depth)
open ParityProgressWitness (height)
open Reopen (tip bud H)
open Reopen.Gauge (start ancestorPay)
open Reopen.Gauge.Spine (localPay)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {sc : Scalars P} {h : Harvest F P}
  {k l y z : Nat}

theorem depthCellContact (a : h.Contact sc u) (mk : k∈h.ledger.cs) (ml : l∈h.ledger.cs)
    (yin : h.ledger.sets k y=true) (zout : h.ledger.sets k z=false) :
    (if h.ledger.sets l y then h.ledger.q l else 0) =
    (if h.ledger.sets l (bud h.ledger k) then h.ledger.q l else 0)+
    (if l=k then h.ledger.q k else 0)+
    (if h.ledger.sets l y=h.ledger.sets l z then 0 else fee h.ledger k l) := by
  let W := h.ledger
  obtain ⟨tk,bk,_⟩ := ownSidesContact a mk
  obtain ⟨tl,bl,_⟩ := ownSidesContact a ml
  by_cases eq : l=k
  · subst l
    rw [yin,bk,zout]
    simp [fee]
    grind
  have same := twinSameContact a ml mk eq
  have sides := twinSameContact a mk ml (Ne.symm eq)
  rcases a.cards.shape.lam _ mk _ ml with below|above|apart
  · have both : W.sets l y=true := below _ yin
    have b : W.sets l (bud W k)=true := same.symm.trans (below _ tk)
    have no : W.sets k (tip W l)≠true := fun t=>
      Bool.false_ne_true (bl.symm.trans (below _ (sides.symm.trans t)))
    change (if W.sets l y then W.q l else 0)=_
    rw [both,show h.ledger.sets l (bud h.ledger k)=true from b]
    have zero : fee W k l=0 := ite_eq_right (fun n=>no n.2)
    rw [show fee h.ledger k l=0 from zero,ite_eq_right eq]
    split <;> grind
  · have bo : W.sets l (bud W k)=false :=
      Bool.eq_false_iff.mpr (fun t=>Bool.false_ne_true (bk.symm.trans (above _ t)))
    have zo : W.sets l z=false :=
      Bool.eq_false_iff.mpr (fun t=>Bool.false_ne_true (zout.symm.trans (above _ t)))
    have yes : W.sets k (tip W l)=true := above _ tl
    have feeEq : fee W k l=W.q l := ite_eq_left ⟨eq,yes⟩
    rw [show h.ledger.sets l (bud h.ledger k)=false from bo,show h.ledger.sets l z=false from zo,
      show fee h.ledger k l=h.ledger.q l from feeEq,ite_eq_right eq]
    cases p : h.ledger.sets l y <;> simp [p] <;> grind
  · have yl : W.sets l y=false := apart _ yin
    have b : W.sets l (bud W k)=false := same.symm.trans (apart _ tk)
    have no : W.sets k (tip W l)≠true := fun t=>
      Bool.false_ne_true ((apart _ t).symm.trans tl)
    have zero : fee W k l=0 := ite_eq_right (fun t=>no t.2)
    rw [show h.ledger.sets l y=false from yl,show h.ledger.sets l (bud h.ledger k)=false from b,
      ite_eq_right eq,show fee h.ledger k l=0 from zero]
    split <;> grind

theorem depthCrossContact (a : h.Contact sc u) (mk : k∈h.ledger.cs)
    (yin : h.ledger.sets k y=true) (zout : h.ledger.sets k z=false) :
    depth h.ledger.sets h.ledger.q h.ledger.cs y =
      depth h.ledger.sets h.ledger.q h.ledger.cs (bud h.ledger k) +
      h.ledger.q k + sep h.ledger.sets (fee h.ledger k) h.ledger.cs y z := by
  let W := h.ledger
  suffices ∀ (ls : List Nat),ls.Nodup→ls⊆W.cs→
      depth W.sets W.q ls y=depth W.sets W.q ls (bud W k)+
        (if k∈ls then W.q k else 0)+sep W.sets (fee W k) ls y z by
    rw [this _ a.phase.base.escrow.unique (fun _ m=>m),ite_eq_left mk]
  intro ls
  induction ls with
  | nil => intro _ _;simp [depth,sep];grind
  | cons l ls ih =>
    intro nd sub
    obtain ⟨fresh,nts⟩ := List.nodup_cons.mp nd
    rw [depth,depth,sep,ih nts (fun _ m=>sub (List.mem_cons_of_mem _ m))]
    have p := depthCellContact a mk (sub List.mem_cons_self) yin zout
    change (if W.sets l y then W.q l else 0) = _ at p
    rw [p]
    by_cases e : l=k
    · subst l
      simp only [ite_eq_left rfl,ite_eq_right fresh,ite_eq_left (show k∈k::ls from List.mem_cons_self)]
      grind
    simp only [ite_eq_right e,List.mem_cons,or_iff_right (Ne.symm e)]
    grind

theorem adjustedContact (a : h.Contact sc u) (mk : k∈h.board.new)
    (cross : h.crossSite k y) :
    cost (sep h.ledger.sets (fee h.ledger k) h.ledger.cs) (edges h) =
    price (localPay h.ledger k) h.sites+
      (sep h.ledger.sets (fee h.ledger k) h.ledger.cs y (h.board.matching y)-h.ledger.p y) := by
  let W := h.ledger
  let S := W.sets k
  let f := fee W k
  let m := h.board.matching
  let Q := sep W.sets f W.cs
  let p := localPay W k
  let R := fun i j=>p i+p j
  let d := Q y (m y)-W.p y
  have m₀ := (a.visitedFee mk).1
  obtain ⟨i,c,unique⟩ := a.crossing mk
  have which (j) (c : h.crossSite k j) : j=y := (unique j c).trans (unique y cross).symm
  have here : ∀ e∈edges h,Q e.1 e.2=R e.1 e.2+(if S e.1=S e.2 then 0 else d) := by
    intro e me
    by_cases same : S e.1=S e.2
    · have ee : Q e.1 e.2=R e.1 e.2 := edgeEqualContact a m₀ same (edgeTightContact a me)
      rw [ite_eq_left same,ee]
      change R e.1 e.2=R e.1 e.2+0
      grind
    rw [ite_eq_right same]
    have c := chooseInsideContact a me same
    have out := which _ c
    change (if S e.1 then e.1 else e.2)=y at out
    obtain ⟨_,_,e12,e21⟩ := edgeEndsContact a me
    by_cases inRow : S e.1=true
    · have kx : e.1=y := by simpa only [ite_eq_left inRow] using out
      have ky : e.2=m y := e12.symm.trans (congrArg m kx)
      rw [kx,ky]
      change Q y (m y)=p y+p (m y)+d
      simp only [p,localPay,cross.2.1,ite_true,cross.2.2,Bool.false_eq_true,ite_false,d]
      grind
    have ky : e.2=y := by simpa only [ite_eq_right inRow] using out
    have kx : e.1=m y := e21.symm.trans (congrArg m ky)
    rw [kx,ky]
    change Q (m y) y=p (m y)+p y+d
    rw [show Q (m y) y=Q y (m y) from ParityTight.sep_symm _ _ _ _ _]
    simp only [p,localPay,cross.2.1,ite_true,cross.2.2,Bool.false_eq_true,ite_false,d]
    grind
  have prices : cost R (edges h)=price p h.sites := by
    rw [ParityTight.eq_edges p R (fun _ _=>rfl),price_perm _ (edgeUseContact a).1]
  change cost Q (edges h)=price p h.sites+d
  rw [costCorrection Q R S d _ here,prices,countNewContact a mk,copies,copies]
  grind

theorem oldCrossPriceContact (a : h.Contact sc u) (mk : k∈h.board.new)
    (cross : h.crossSite k y) :
    H h.ledger y-Reopen.Gauge.start h.ledger k=price h.board.a (h.cutReal k) := by
  let W := h.ledger
  let m := h.board.matching
  have mem := (a.visitedFee mk).1
  have q := (ownSidesContact a mem).2.2
  have eq := adjustedContact a mk cross
  rw [sumFeesContact a,priceFeesContact a mk] at eq
  have depth := depthCrossContact a mem cross.2.1 cross.2.2
  unfold Reopen.Gauge.start ancestorPay H height
  rw [depth]
  grind

theorem budBelowContact (a : h.Contact sc u) (mk : k∈h.ledger.cs)
    (yin : h.ledger.sets k y=true) :
    ∀ l∈h.ledger.cs,h.ledger.sets l (bud h.ledger k)=true → h.ledger.sets l y=true := by
  intro l ml on
  obtain ⟨tk,bk,_⟩ := ownSidesContact a mk
  by_cases eq : l=k
  · subst l
    exact False.elim (Bool.false_ne_true (bk.symm.trans on))
  rcases a.cards.shape.lam _ mk _ ml with q|q|apart
  · exact q _ yin
  · exact False.elim (Bool.false_ne_true (bk.symm.trans (q _ on)))
  have same := twinSameContact a ml mk eq
  exact False.elim (Bool.false_ne_true ((apart _ tk).symm.trans (same.trans on)))

theorem oldCrossAnchorContact (a : h.Contact sc u) (busy : h.Busy u) (mk : k∈h.board.new) :
    ∃ y, h.crossSite k y ∧ y∈h.walk ∧ Reopen.Gauge.exposed h.front.desk.shelf h.ledger k y ∧
      H h.ledger y-Reopen.Gauge.start h.ledger k=price h.board.a (h.cutReal k) := by
  obtain ⟨y,cross,_⟩ := a.crossing mk
  have reach := (a.crossWire cross).1
  have eq := oldCrossPriceContact a mk cross
  have mem := (a.visitedFee mk).1
  have nonzero : price h.board.a (h.cutReal k) ≠ 0 := by
    intro contra
    have v := a.visitedNonzero busy mk
    have neg := reverseSigned (L:=h.cutReal k) (fun i mi=>a.flipped (List.mem_filter.mp mi).1)
    apply v
    rw [show (h.board.R++h.board.Z).filter (h.board.zones k)=h.cutReal k from rfl,neg,contra]
    grind
  have noBud : h.board.matching y≠bud h.ledger k := by
    intro isBud
    have wire := (a.crossWire cross).2.2.2
    rw [isBud,ParityTight.sep_symm,ParityShieldPort.diff (budBelowContact a mem cross.2.1)] at wire
    apply nonzero
    rw [←eq]
    unfold Reopen.Gauge.start ancestorPay H height
    grind
  exact ⟨y,cross,reach,a.crossExposed cross noBud,eq⟩

end PortChart.Exit.OldCross

#print axioms PortChart.Exit.Harvest.Contact.onShelf
#print axioms PortChart.Exit.Harvest.Contact.oldMatch
#print axioms PortChart.Exit.Harvest.Contact.crossing
#print axioms PortChart.Exit.Harvest.Contact.crossWire
#print axioms PortChart.Exit.Harvest.Contact.crossExposed
#print axioms PortChart.Exit.OldCross.edgeUseContact
#print axioms PortChart.Exit.OldCross.edgeEndsContact
#print axioms PortChart.Exit.OldCross.edgeTightContact
#print axioms PortChart.Exit.OldCross.ownSidesContact
#print axioms PortChart.Exit.OldCross.twinSameContact
#print axioms PortChart.Exit.OldCross.edgeSideContact
#print axioms PortChart.Exit.OldCross.chooseInsideContact
#print axioms PortChart.Exit.OldCross.edgeCrossSameContact
#print axioms PortChart.Exit.OldCross.edgesNodupContact
#print axioms PortChart.Exit.OldCross.crossListContact
#print axioms PortChart.Exit.OldCross.countNewContact
#print axioms PortChart.Exit.OldCross.edgeEqualContact
#print axioms PortChart.Exit.OldCross.notVisitedContact
#print axioms PortChart.Exit.OldCross.sumFeesContact
#print axioms PortChart.Exit.OldCross.pairFeeContact
#print axioms PortChart.Exit.OldCross.priceFeesContact
#print axioms PortChart.Exit.OldCross.depthCellContact
#print axioms PortChart.Exit.OldCross.depthCrossContact
#print axioms PortChart.Exit.OldCross.adjustedContact
#print axioms PortChart.Exit.OldCross.oldCrossPriceContact
#print axioms PortChart.Exit.OldCross.budBelowContact
#print axioms PortChart.Exit.OldCross.oldCrossAnchorContact
