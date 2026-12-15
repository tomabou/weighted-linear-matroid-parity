import PortChartDocket
import PortChartCutPrice

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable
open Spine (depths)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P}
  {h : Harvest F P} {k i j l x y : Nat}


variable [Field F] [DecidableEq F] [LE P] [DecidableLE P] {sc : Scalars P}
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]


omit [Field F] [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem socket (m : k∈h.board.new) :
    h.board.active k ∈ h.board.newGates := List.mem_map.mpr ⟨k,m,rfl⟩

theorem fees (a : h.Sound sc u s w) (m : k∈h.board.new) :
    let b := h.board
    let p := b.active k
    let x := (b.tags b.matching).src p.row
    b.signed p.row = b.a x - b.amount p.row x ∧
    b.signed p.col = b.a (b.matching x) - b.amount p.col (b.matching x) := by
  let b := h.board
  let p := b.active k
  let x := (b.tags b.matching).src p.row
  let ann := a.annotation
  have hp := socket m
  have gp : p∈b.gates := List.mem_append_right _ hp
  have rt : p.row∈b.T := (ann.plan.data.new _ hp).1
  have cc : p.col∈b.C := (ann.plan.data.new _ hp).2
  have tr : p.row∉b.src := ann.plan.labels.fresh _ rt
  have tc : p.col∈b.src := List.mem_append_right _ cc
  obtain ⟨r,c⟩ := ann.place gp
  have off : p.col∉b.rows := fun z=>ann.plan.post _ c (List.mem_append_left _ z)
  obtain ⟨_,f,_,o,_,_,_,q,up,_⟩ := a.after
  have upd : ann.up f q := up
  have cp := ann.copyRule o upd _ hp
  have symm : b.amount x p.row=b.amount p.row x := ParityTight.sep_symm _ _ _ _ _
  change b.signed p.row=b.a x - b.amount p.row x ∧
      b.signed p.col=b.a (b.matching x) - b.amount p.col (b.matching x)
  change p.row∈b.rows at r
  change q p.row = b.amount x p.row - b.a x ∧
    q p.col=b.amount p.col (b.matching x)-b.a (b.matching x) at cp
  have left : b.signed p.row=b.prices q p.row :=
    ann.readPrice o upd _ (List.mem_append_left _ r)
  have right : b.signed p.col=b.prices q p.col :=
    ann.readPrice o upd _ (List.mem_append_right _ c)
  rw [left,right,Proposal.prices,ParityDecode.signed,ParityPivotDual.col,ite_eq_left r,ite_eq_right tr,
    ParityDecode.signed,ParityPivotDual.col,ite_eq_right off,ite_eq_left tc,cp.1,cp.2,symm]
  grind only

theorem aligned (a : h.Sound sc u s w) (m : k∈h.board.new) :
    let v := reserve h.board
    ∃ y,h.crossSite k y ∧ v.p (tip v k) = h.ledger.p y - h.board.amount (tip v k) y := by
  let v := reserve h.board
  let b := h.board
  let p := b.active k
  let x := (b.tags b.matching).src p.row
  let y := b.matching x
  let ann := a.annotation
  have mk := (a.visitedFee m).1
  have gp : p∈b.newGates := socket m
  have rx : x∈b.X := ann.schedule.fromRow _ gp
  have yy : y∈b.Y := (ann.only.1.row _ rx).1
  have inv : b.matching y=x := (ann.only.1.row _ rx).2.1
  have mx : x∈h.sites := List.mem_append_left _ rx
  have my : y∈h.sites := List.mem_append_right _ yy
  have cross : p.mark x=true ∧ p.mark y=false := ann.schedule.cross _ gp
  have inside : ParityConnectGate.Ports b.zones b.cs b.active k := (ann.indexed mk).2
  have old (j : Nat) (mj : j∈h.sites) : h.ledger.sets k j=p.tipRow ↔ p.mark j=true := by
    have eq : (p.mark j=p.tipRow) ↔ b.zones k j=true := inside.same _
    have z : b.zones k j=h.ledger.sets k j :=
      h.ledger.oldZone (a:=h.front.desk) (a.onShelf mj) _
    rw [z] at eq
    cases t : p.tipRow <;> cases u : p.mark j <;> cases s : h.ledger.sets k j <;> grind only
  have sideX : h.ledger.sets k x=p.tipRow := (old x mx).mpr cross.1
  have sideY : h.ledger.sets k y=(!p.tipRow) := by
    have ne : h.ledger.sets k y≠p.tipRow := fun eq=>
      Bool.false_ne_true (cross.2.symm.trans ((old y my).mp eq))
    cases e : p.tipRow <;> cases d : h.ledger.sets k y <;> grind only
  have flag : v.sets k (v.link k).1=p.tipRow := by
    have axis : p.row∈(rack h.board).axes := (ann.twinIn mk).1
    exact (maskAxis _ _ axis).trans (ParityConnectGate.side inside).1
  change ∃ z,h.crossSite k z ∧ v.p (tip v k) = h.ledger.p z - b.amount (tip v k) z
  cases e : p.tipRow with
  | false =>
    refine ⟨y,⟨my,sideY.trans (by rw [e];rfl),?_⟩,?_⟩
    · change h.ledger.sets k (b.matching y)=false
      rw [inv,sideX,e]
    rw [tip,flag,e,ite_eq_right Bool.false_ne_true]
    exact (fees a m).2
  | true =>
    refine ⟨x,⟨mx,sideX.trans e,sideY.trans (by rw [e];rfl)⟩,?_⟩
    rw [tip,flag,e,ite_eq_left rfl]
    exact (fees a m).1

theorem sameTip (a : h.Sound sc u s w) (m : k∈h.board.cs) :
    h.ledger.copied h.front.desk.vacant (tip (reserve h.board) k)=tip h.ledger k := by
  have on := (Docket.vault a.vault).both (a.annotation.rosterOrder.mem_iff.mpr m)
  have pair := Heritage.endpoints a m
  have live := a.vault.scope _ (a.annotation.rosterOrder.mem_iff.mpr m) _ on.1
  let v := reserve h.board
  let c := h.ledger.copied h.front.desk.vacant
  have inside : h.ledger.sets k (c (tip v k))=true :=
    (maskAxis _ _ live).symm.trans on.1
  have eq : c (tip v k)=(h.ledger.link k).1 ∨ c (tip v k)=(h.ledger.link k).2 := by
    rw [tip]
    split
    · rcases pair with m|m
      · exact .inl m.1
      exact .inr m.1
    rcases pair with m|m
    · exact .inr m.2
    exact .inl m.2
  have own := (a.phase.base.escrow.own k m k m).mpr rfl
  change c (tip v k) = tip h.ledger k
  conv => rhs; unfold tip
  cases e : h.ledger.sets k (h.ledger.link k).1 <;>
    cases d : h.ledger.sets k (h.ledger.link k).2 <;> grind only

theorem samePrice (a : h.Sound sc u s w) (m : k∈h.board.cs)
    (v : h.crossSite k y) :
    h.board.amount (tip (reserve h.board) k) y =
    sep h.ledger.sets h.ledger.q h.ledger.cs (tip h.ledger k) y := by
  let w := h.ledger
  let n := h.front.desk.vacant
  let t := tip (reserve h.board) k
  have c : w.copied n t=tip w k := sameTip a m
  have p : w.copied n y=y := w.present (a:=h.front.desk) (a.onShelf v.1)
  change sep (w.zones n) w.q w.cs t y=sep w.sets w.q w.cs (tip w k) y
  suffices ∀l,sep (w.zones n) w.q l t y=sep w.sets w.q l (tip w k) y from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    have c₁ : w.zones n i t=w.sets i (tip w k) := congrArg (w.sets i) c
    have c₂ : w.zones n i y=w.sets i y := congrArg (w.sets i) p
    rw [sep,sep,c₁,c₂,ih]

/-- The actual proposal copies its old interior crossing endpoint's
height, regardless of which side was row-oriented. -/
theorem startAt (a : h.Sound sc u s w) (m : k∈h.board.new)
    (v : h.crossSite k y) : start (reserve h.board) k=H h.ledger y := by
  obtain ⟨i,x,eq⟩ := aligned a m
  obtain ⟨z,_,same⟩ := a.crossing m
  have iz := (same i x).trans (same y v).symm
  subst i
  have mk := (a.visitedFee m).1
  have after := Docket.vault a.vault
  have ma := a.annotation.rosterOrder.mem_iff.mpr mk
  have mp := after.fromTip ma
  have live := a.vault.scope _ ma _ (after.both ma).1
  have depthEq := Heritage.depthEq a live
  rw [sameTip a mk] at depthEq
  rw [samePrice a mk v,(Docket.original a).inside mk v.2.1] at eq
  rw [← mp]
  change (reserve h.board).p (tip (reserve h.board) k)-depths (reserve h.board)
    (tip (reserve h.board) k) = h.ledger.p y-depths h.ledger y
  rw [depthEq,eq]
  grind only

theorem deltaStart (a : h.Sound sc u s w) (m : k∈h.board.cs) :
    start (reserve h.board) k=start h.ledger k+price h.board.a (h.cutReal k) := by
  rcases List.mem_append.mp (a.annotation.all.mem_iff.mpr m) with old|new
  · have empty : h.cutReal k=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro i mi
      have t : i∈h.sites := (a.exact.2.2.1).subset (a.selectedReal.mp mi).2
      exact (ParityTight.zero _).mp (a.annotation.scan.missed _ old) i t
    rw [Heritage.fixedStart a old,empty]
    change _ = _+0
    grind only
  obtain ⟨y,cross,_⟩ := a.crossing new
  rw [startAt a new cross,←OldCross.oldCrossPrice a new cross]
  grind only

theorem deltaTip (a : h.Sound sc u s w) (m : k∈h.board.cs) :
    (reserve h.board).p (tip (reserve h.board) k) =
      h.ledger.p (tip h.ledger k)+price h.board.a (h.cutReal k) := by
  have old := (Docket.original a).startTip m
  have after := (Docket.vault a.vault).startTip (a.annotation.rosterOrder.mem_iff.mpr m)
  rw [Heritage.ancestorEq a m,deltaStart a m] at after
  have same : (reserve h.board).q k=h.ledger.q k := rfl
  grind only

#print axioms socket
#print axioms fees
#print axioms aligned
#print axioms sameTip
#print axioms samePrice
#print axioms startAt
#print axioms deltaStart
#print axioms deltaTip
end PortChart.Exit.Reopen.Gauge
