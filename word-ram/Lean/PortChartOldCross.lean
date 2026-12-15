import PortChartShiftPrice
import PortChartGaugeSettled
import ParityAgenda

/-! The actual old augmenting matching has exactly one edge crossing
a selected normal cut. The witness is a real endpoint of the actual
itinerary and its real matching partner, not a guessed port. -/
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

abbrev Harvest.sites (h : Harvest F P) := h.board.X++h.board.Y

theorem Harvest.Sound.onShelf (a : h.Sound sc u s w) :
    h.sites ⊆ h.front.desk.shelf.axes := by
  have e := a.phase.base.escrow
  have r := a.phase.base.armed.ready
  have loc := e.window r.live a.cards.openEdges
  have sub := r.live.onShelf loc a.cards.ports a.collision a.distinct
  intro i m
  exact sub ((a.exact.2.2.1.mem_iff).mpr m)

theorem Harvest.Sound.oldMatch (a : h.Sound sc u s w) :
    Match (h.ledger.wires h.front.desk) (fun i=>i∈h.sites) h.board.matching :=
  (h.ledger.sameMatching a.onShelf h.board.matching).mpr a.originalMatch

def Harvest.crossSite (h : Harvest F P) (k y : Nat) : Prop :=
  y∈h.sites ∧ h.ledger.sets k y=true ∧ h.ledger.sets k (h.board.matching y)=false

theorem Harvest.Sound.crossing (a : h.Sound sc u s w) (m : k∈h.board.new) :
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

theorem Harvest.Sound.crossWire (a : h.Sound sc u s w) {y : Nat} (x : h.crossSite k y) :
    y∈h.walk ∧ h.board.matching y∈h.walk ∧
      ForestLine.Touch h.front.desk.shelf.M y (h.board.matching y) ∧
      sep h.ledger.sets h.ledger.q h.ledger.cs y (h.board.matching y) =
        h.ledger.p y+h.ledger.p (h.board.matching y) := by
  have inWalk (j : Nat) : j∈h.walk ↔ j∈h.sites := a.exact.2.2.1.mem_iff
  have q := a.oldMatch.edge y x.1
  exact ⟨(inWalk y).mpr x.1,(inWalk (h.board.matching y)).mpr (a.oldMatch.maps y x.1),q.1,q.2⟩

theorem Harvest.Sound.crossExposed (a : h.Sound sc u s w) {y : Nat}
    (x : h.crossSite k y) (n : h.board.matching y≠bud h.ledger k) :
    exposed h.front.desk.shelf h.ledger k y := by
  refine ⟨h.board.matching y,?_,(a.crossWire x).2.2.1⟩
  simp [cabin,x.2.2,n]

#print axioms Harvest.Sound.crossing
#print axioms Harvest.Sound.crossExposed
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

theorem pairs {M : Nat→Nat→F} {X Y : List Nat} {m : Nat→Nat}
    (ndX : X.Nodup) (ndY : Y.Nodup) (h : ParityNonzero.Pair M X Y m) :
    Uses M X Y (X.map (fun i=>(i,m i))) := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => exact ⟨.refl _,by simp,by simp⟩
    | cons y ys => exact False.elim (List.not_mem_nil ((h.col y List.mem_cons_self).1))
  | cons i xs ih =>
    have ⟨mz,back,nz⟩ := h.row i List.mem_cons_self
    obtain ⟨new,dx⟩ := List.nodup_cons.mp ndX
    have trim : ParityNonzero.Pair M xs (Y.erase (m i)) m := by
      constructor
      · intro j hj
        obtain ⟨qy,qb,qn⟩ := h.row j (List.mem_cons_of_mem _ hj)
        have neq : m j≠m i := by
          intro eq
          have same := congrArg m eq
          rw [qb,back] at same
          exact new (same ▸ hj)
        exact ⟨ndY.mem_erase_iff.mpr ⟨neq,qy⟩,qb,qn⟩
      · intro j hj
        obtain ⟨diff,old⟩ := ndY.mem_erase_iff.mp hj
        obtain ⟨qx,qb⟩ := h.col j old
        have neq : m j≠i := by intro e; exact diff (qb.symm.trans (congrArg m e))
        exact ⟨(List.mem_cons.mp qx).resolve_left neq,qb⟩
    have sub := ih dx (ndY.erase _) trim
    exact ParityShieldDet.extend (List.perm_cons_erase mz) nz sub

def edges (h : Harvest F P) := h.board.X.map (fun i=>(i,h.board.matching i))

theorem edgeUse (a : h.Sound sc u s w) : Uses h.board.M h.board.X h.board.Y (edges h) :=
  pairs (List.nodup_append.mp a.exact.2.2.2.1).1
    (List.nodup_append.mp a.exact.2.2.2.1).2.1 a.exact.2.2.2.2.2.1

theorem edgeEnds (a : h.Sound sc u s w) {e : Nat×Nat} (m : e∈edges h) :
    e.1∈h.sites ∧ e.2∈h.sites ∧ h.board.matching e.1=e.2 ∧ h.board.matching e.2=e.1 := by
  obtain ⟨i,inX,rfl⟩ := List.mem_map.mp m
  have pp := a.exact.2.2.2.2.2.1.row i inX
  exact ⟨List.mem_append_left _ inX,List.mem_append_right _ pp.1,rfl,pp.2.1⟩

theorem edgeTight (a : h.Sound sc u s w) {e : Nat×Nat} (m : e∈edges h) :
    sep h.ledger.sets h.ledger.q h.ledger.cs e.1 e.2=h.ledger.p e.1+h.ledger.p e.2 := by
  obtain ⟨left,right,mate,_⟩ := edgeEnds a m
  have z := (a.oldMatch.edge _ left).2
  rwa [mate] at z

theorem ownSides (a : h.Sound sc u s w) (m : k∈h.ledger.cs) :
    h.ledger.sets k (tip h.ledger k)=true ∧ h.ledger.sets k (bud h.ledger k)=false ∧
      h.ledger.p (tip h.ledger k)+h.ledger.p (bud h.ledger k)=h.ledger.q k := by
  have n := (a.phase.base.escrow.own _ m _ m).mpr rfl
  have q := a.phase.base.escrow.due k m
  unfold tip bud
  cases e : h.ledger.sets k (h.ledger.link k).1 <;> cases f : h.ledger.sets k (h.ledger.link k).2 <;>
    simp [e,f] at n ⊢ <;> grind

theorem twinSame (a : h.Sound sc u s w) (m : k∈h.ledger.cs) (n : l∈h.ledger.cs) (diff : k≠l) :
    h.ledger.sets k (tip h.ledger l)=h.ledger.sets k (bud h.ledger l) := by
  have all := (a.phase.base.escrow.own _ m _ n).mp
  have eq : h.ledger.sets k (h.ledger.link l).1=h.ledger.sets k (h.ledger.link l).2 :=
    Classical.byContradiction (fun off=>diff (all off))
  unfold tip bud
  split <;> first | exact eq | exact eq.symm

def fee (w : Books P) (k l : Nat) := if l≠k ∧ w.sets k (tip w l)=true then w.q l else 0

theorem edgeSide (a : h.Sound sc u s w) (m : k∈h.ledger.cs) (n : l∈h.ledger.cs)
    (same : h.ledger.sets k i=h.ledger.sets k j) (cross : h.ledger.sets l i≠h.ledger.sets l j) :
    fee h.ledger k l=(if h.ledger.sets k i then h.ledger.q l else 0) := by
  let H := h.ledger
  have lk : l≠k := fun e=>cross (e ▸ same)
  have ⟨inside,outside,_⟩ := ownSides a n
  have eq := twinSame a m n (Ne.symm lk)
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

#print axioms pairs
#print axioms edgeUse
#print axioms edgeSide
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

def inside (S : Nat→Bool) (e : Nat×Nat) := if S e.1 then e.1 else e.2

theorem chooseInside (a : h.Sound sc u s w) {e : Nat×Nat} (me : e∈edges h)
    (c : h.ledger.sets k e.1≠h.ledger.sets k e.2) :
    h.crossSite k (inside (h.ledger.sets k) e) := by
  obtain ⟨i,j,ij,ji⟩ := edgeEnds a me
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

theorem edgeCrossSame (a : h.Sound sc u s w) {e f : Nat×Nat} (me : e∈edges h) (mf : f∈edges h)
    (_ce : h.ledger.sets k e.1≠h.ledger.sets k e.2)
    (_cf : h.ledger.sets k f.1≠h.ledger.sets k f.2)
    (eq : inside (h.ledger.sets k) e=inside (h.ledger.sets k) f) : e=f := by
  obtain ⟨_,_,ej,ei⟩ := edgeEnds a me
  obtain ⟨_,_,fj,fi⟩ := edgeEnds a mf
  have dis := (List.nodup_append.mp a.exact.2.2.2.1).2.2
  have io := (edgeUse a).2.1 e me
  have fo := (edgeUse a).2.1 f mf
  unfold inside at eq
  split at eq <;> split at eq
  · exact Prod.ext eq (ej.symm.trans ((congrArg h.board.matching eq).trans fj))
  · exact False.elim (dis _ io.1 _ fo.2 eq)
  · exact False.elim (dis _ fo.1 _ io.2 eq.symm)
  exact Prod.ext (ei.symm.trans ((congrArg h.board.matching eq).trans fi)) eq

theorem edgesNodup (a : h.Sound sc u s w) : (edges h).Nodup := by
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

theorem crosses_eq_length (S : Nat→Bool) (m : List (Nat×Nat)) :
    ParityBud.crosses S m=(m.filter (fun e=>decide (S e.1≠S e.2))).length := by
  induction m with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,j⟩:=e
    by_cases p : S i=S j
    · rw [ParityBud.crosses,ite_eq_left p,List.filter_cons]
      simp only [decide_eq_false (show ¬ S i≠S j from fun f=>f p),Bool.false_eq_true,ite_false,Nat.zero_add]
      exact ih
    · rw [ParityBud.crosses,ite_eq_right p,List.filter_cons]
      simp only [decide_eq_true p,ite_true,List.length_cons,ih]
      omega

theorem crossList (a : h.Sound sc u s w) (m : k∈h.board.new) :
    ∃ e,
      (edges h).filter (fun e=>decide (h.ledger.sets k e.1≠h.ledger.sets k e.2))=[e] := by
  let S := h.ledger.sets k
  obtain ⟨y,cross,uniq⟩ := a.crossing m
  have covers := (edgeUse a).1.mem_iff (a:=y)
  obtain ⟨e,me,loc⟩ := ParityTight.ends_iff.mp (covers.mpr cross.1)
  obtain ⟨_,_,ei,ej⟩ := edgeEnds a me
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
    exact edgeCrossSame a fe me q yEnds ((uniq _ (chooseInside a fe q)).trans (uniq _ (chooseInside a me yEnds)).symm)
  have nd : xs.Nodup := List.filter_sublist.nodup (edgesNodup a)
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

theorem countNew (a : h.Sound sc u s w) (m : k∈h.board.new) :
    ParityBud.crosses (h.ledger.sets k) (edges h)=1 := by
  obtain ⟨e,p⟩ := crossList a m
  rw [crosses_eq_length,p]
  rfl

#print axioms crossList
#print axioms countNew
end PortChart.Exit.OldCross
