import PortChartContactGauge
import PortChartDocket
import PortChartRenewal
import PortChartNewSign
import PortChartBearingTurn
import PortChartPositioned
import PortChartPositionReentry

set_option linter.unusedSectionVars false

/-!
# Signed, traversal-independent Rotate transport

The contact proofs below use the same cut, table and gauge operations
as the forward-only development but need no forward traversal witness.
-/

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable
open Spine (depths)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P}
  {h : Harvest F P} {k i j l x y : Nat}

variable [Field F]
variable [DecidableEq F] [LE P] [DecidableLE P] {sc : Scalars P}
variable {g : Tray F}

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]

omit [LT P] [Std.LawfulOrderLT P] in
theorem Docket.originalContact (v : h.Contact sc u) : Docket h.ledger :=
  ⟨v.cards.shape,v.phase.base.escrow.unique,v.phase.base.escrow.own,v.phase.base.escrow.due⟩

end PortChart.Exit.Reopen.Gauge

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

theorem feesContact (a : h.Contact sc u) (m : k∈h.board.new) :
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

theorem alignedContact (a : h.Contact sc u) (m : k∈h.board.new) :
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
    exact (feesContact a m).2
  | true =>
    refine ⟨x,⟨mx,sideX.trans e,sideY.trans (by rw [e];rfl)⟩,?_⟩
    rw [tip,flag,e,ite_eq_left rfl]
    exact (feesContact a m).1

theorem sameTipContact (a : h.Contact sc u) (m : k∈h.board.cs) :
    h.ledger.copied h.front.desk.vacant (tip (reserve h.board) k)=tip h.ledger k := by
  have on := (Docket.vault a.vault).both (a.annotation.rosterOrder.mem_iff.mpr m)
  have pair := Heritage.endpointsContact a m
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

theorem samePriceContact (a : h.Contact sc u) (m : k∈h.board.cs)
    (v : h.crossSite k y) :
    h.board.amount (tip (reserve h.board) k) y =
    sep h.ledger.sets h.ledger.q h.ledger.cs (tip h.ledger k) y := by
  let w := h.ledger
  let n := h.front.desk.vacant
  let t := tip (reserve h.board) k
  have c : w.copied n t=tip w k := sameTipContact a m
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

theorem startAtContact (a : h.Contact sc u) (m : k∈h.board.new)
    (v : h.crossSite k y) : start (reserve h.board) k=H h.ledger y := by
  obtain ⟨i,x,eq⟩ := alignedContact a m
  obtain ⟨z,_,same⟩ := a.crossing m
  have iz := (same i x).trans (same y v).symm
  subst i
  have mk := (a.visitedFee m).1
  have after := Docket.vault a.vault
  have ma := a.annotation.rosterOrder.mem_iff.mpr mk
  have mp := after.fromTip ma
  have live := a.vault.scope _ ma _ (after.both ma).1
  have depthEq := Heritage.depthEqContact a live
  rw [sameTipContact a mk] at depthEq
  rw [samePriceContact a mk v,(Docket.originalContact a).inside mk v.2.1] at eq
  rw [← mp]
  change (reserve h.board).p (tip (reserve h.board) k)-depths (reserve h.board)
    (tip (reserve h.board) k) = h.ledger.p y-depths h.ledger y
  rw [depthEq,eq]
  grind only

theorem deltaStartContact (a : h.Contact sc u) (m : k∈h.board.cs) :
    start (reserve h.board) k=start h.ledger k+price h.board.a (h.cutReal k) := by
  rcases List.mem_append.mp (a.annotation.all.mem_iff.mpr m) with old|new
  · have empty : h.cutReal k=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro i mi
      have t : i∈h.sites := (a.exact.2.2.1).subset (a.selectedReal.mp mi).2
      exact (ParityTight.zero _).mp (a.annotation.scan.missed _ old) i t
    rw [Heritage.fixedStartContact a old,empty]
    change _ = _+0
    grind only
  obtain ⟨y,cross,_⟩ := a.crossing new
  rw [startAtContact a new cross,←OldCross.oldCrossPriceContact a new cross]
  grind only

theorem deltaTipContact (a : h.Contact sc u) (m : k∈h.board.cs) :
    (reserve h.board).p (tip (reserve h.board) k) =
      h.ledger.p (tip h.ledger k)+price h.board.a (h.cutReal k) := by
  have old := (Docket.originalContact a).startTip m
  have after := (Docket.vault a.vault).startTip (a.annotation.rosterOrder.mem_iff.mpr m)
  rw [Heritage.ancestorEqContact a m,deltaStartContact a m] at after
  have same : (reserve h.board).q k=h.ledger.q k := rfl
  grind only

end PortChart.Exit.Reopen.Gauge

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel}

variable {z : Disc} [LE P] {sc : Scalars P}
open ParityPriceRead (Enc)
open ParityRoute (code)
open PortChartRebase (Thin)

variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem quietAfterContact (a : h.Contact sc u) (m : k∈h.board.cs) :
    Quiet u h.board.B' (reserve h.board) k := by
  intro l inner
  have even := a.phase.even
  have n := realBound even inner.1
  have p : ParityCode.pair l∈graph u := PortLaunch.fullPair even (by omega)
  exact (a.interiorPair m p (maskLive _ inner.2).2).2.2

theorem chartWordsContact (a : h.Contact sc u) (busy : h.Busy u)
    (fresh : ∀k∈h.board.new,∃z,Bearings sc u h.board.B' (reserve h.board) k z) :
    NewWords sc u h routes := by
  intro g k ks r m reach v _ pivot children spec
  have same : g.B=h.board.B' := by
    obtain ⟨xs,_,rfl⟩ := reach
    exact (tour a.vault (selector h) xs).realB
  obtain ⟨z,p⟩ := fresh k m
  have quiet := quietAfterContact a (a.visitedFee m).1
  rw [←same] at p quiet ⊢
  exact (p.selected v pivot a.phase.even quiet children (inZoneContact a busy m) spec).1.node

end PortChart.Exit.Reopen.Gauge

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel}

variable {z : Disc} [LE P] {sc : Scalars P}
open ParityPriceRead (Enc)
open ParityRoute (code)
open PortChartRebase (Thin)

variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem pointwiseContact (a : h.Contact sc u) (mk : k∈h.board.cs) :
    Ground u (reserve h.board) k = Ground u h.ledger k := by
  funext i
  apply propext
  by_cases eq : 2*i∈ends (graph u)
  · simp only [Ground,Heritage.linesContact a mk eq]
  simp [Ground,eq]

theorem simpleSideContact (a : h.Contact sc u) (mk : k∈h.board.cs)
    (p : Plain u (reserve h.board) k i) : Plain u h.ledger k i := by
  refine ⟨(pointwiseContact a mk) ▸ p.1,?_⟩
  intro j ch
  rw [←Heritage.linesContact a ch.key p.1.1]
  exact p.2 j ((Heritage.childrenContact a mk).mpr ch)

theorem rotateChartContact (a : h.Contact sc u) (m : k∈h.board.new) (busy : h.Busy u)
    (v : Bearings sc u h.board.B h.ledger k z)
    (held : ∀ x,h.ledger.sets k x=true → exposed h.front.desk.shelf h.ledger k x →
      Admits sc u h.board.B h.ledger k z x) :
    (z.turn (h.shiftDigits k)).wheel.Chart (List.range (grand u)) (coeff h.board.B')
      (Ground u (reserve h.board) k) := by
  have mk := (a.visitedFee m).1
  obtain ⟨y,cross,_,visible,eq⟩ := OldCross.oldCrossAnchorContact a busy m
  have p := held y cross.2.1 visible
  unfold Admits at p
  rw [eq] at p
  rw [pointwiseContact a mk]
  apply v.chart.certified p _ _ (a.shiftEnc mk) (fun _ h=>a.shiftTurn h.1 h.2) (smallCoeff _)
  · intro l
    by_cases nz : h.shiftDigits k l=0
    · exact .inl nz
    exact .inr (.inl (a.shiftUsed nz).2.2)
  intro l no
  apply Classical.byContradiction
  intro nz
  obtain ⟨yes,m,_⟩ := a.shiftUsed (k:=k) nz
  exact no ⟨groundLine a.phase.even m,yes⟩

theorem rotateTotalContact (a : h.Contact sc u) (mk : k∈h.board.cs)
    (v : Bearings sc u h.board.B h.ledger k z) :
    let r := reserve h.board
    Enc sc (-(r.p (tip r k)+r.p (tip r k)))
      (code (z.turn (h.shiftDigits k)).wheel.total (List.range (grand u))) := by
  have fee := codePlus (a.shiftEnc mk) (a.shiftEnc mk)
  have f := codeLess v.total fee
  dsimp only
  rw [deltaTipContact a mk]
  have eq : (z.turn (h.shiftDigits k)).wheel.total=
      fun i=>z.wheel.total i - (h.shiftDigits k i+h.shiftDigits k i) := by
    funext i
    change z.wheel.total i-2*h.shiftDigits k i=_
    omega
  rw [eq]
  have ne : ∀ x y : Lex P,-(x+y+(x+y))= -(x+x)-(y+y) := by intros; grind only
  rw [ne]
  exact f

theorem rotateChargeContact (a : h.Contact sc u) (mk : k∈h.board.cs)
    (old : Charge u h.ledger k z sc j x) (q : Nat→Int)
    (own : ∀i,q i=if z.wheel.own i=j then h.shiftDigits k i else 0)
    (fee : Enc sc (h.ledger.p x - (reserve h.board).p y) (code q (List.range (grand u)))) :
    Charge u (reserve h.board) k (z.turn (h.shiftDigits k)) sc j y := by
  have eq : (z.turn (h.shiftDigits k)).wheel.side j true =
      fun i=>z.wheel.side j true i - (h.shiftDigits k i-q i) := by
    funext i
    change z.wheel.side j true i -
      (if z.wheel.own i=j then 0 else h.shiftDigits k i) = _
    rw [own]
    split <;> omega
  unfold Charge
  rw [deltaTipContact a mk,eq]
  have alg : ∀ x y u r : Lex P,-y-(u+r)=(-x-u)-(r-(x-y)) := by intros;grind only
  rw [alg (h.ledger.p x)]
  exact codeLess old (codeLess (a.shiftEnc mk) fee)

theorem deltaBudContact (a : h.Contact sc u) (mk : k∈h.board.cs) :
    h.ledger.p (bud h.ledger k)-(reserve h.board).p (bud (reserve h.board) k)=
      price h.board.a (h.cutReal k) := by
  have old := ((Docket.originalContact a).both mk).2.2
  have after := ((Docket.vault a.vault).both (a.annotation.rosterOrder.mem_iff.mpr mk)).2.2
  rw [deltaTipContact a mk] at after
  have q : (reserve h.board).q k=h.ledger.q k := rfl
  grind only

omit [LT P] [Std.LawfulOrderLT P] in
theorem chosenDigitContact (a : h.Contact sc u) (mi : 2*i∈ends (graph u)) :
    h.shiftDigits k i =
      if 2*i∈h.board.R++h.board.Z ∧ h.ledger.sets k (2*i)=true then coeff h.board.B i else 0 := by
  simp only [Harvest.shiftDigits,Harvest.cutReal,List.mem_filter,a.realZone mi]

theorem rotateMarkedContact (a : h.Contact sc u) (mk : k∈h.board.cs)
    (v : Bearings sc u h.board.B h.ledger k z)
    (t : Child (reserve h.board) j k) :
    let v := reserve h.board
    let z₁ := z.turn (h.shiftDigits k)
    z₁.wheel.use (2*j+1) ∧ (∀i,z₁.wheel.Slot (Ground u v k) (2*j+1) i ↔ Ground u v j i) ∧
    Charge u v k z₁ sc (2*j+1) (bud v j) := by
  have d := (Heritage.childrenContact a mk).mp t
  obtain ⟨use,slot,ch⟩ := v.marked j d
  dsimp only
  rw [pointwiseContact a mk,pointwiseContact a d.key]
  refine ⟨use,slot,rotateChargeContact a mk ch (h.shiftDigits j) ?_ ?_⟩
  · intro i
    by_cases inD : z.wheel.own i=2*j+1
    · rw [ite_eq_left inD]
      by_cases inK : Ground u h.ledger k i
      · have inJ := (slot i).mp ⟨inK,inD⟩
        rw [chosenDigitContact a inK.1,chosenDigitContact a inK.1,inK.2,inJ.2]
      have on : h.shiftDigits k i=0 := by
        apply Classical.byContradiction
        intro nz
        obtain ⟨m,z,_⟩ := a.shiftUsed nz
        exact inK ⟨groundLine a.phase.even z,m⟩
      rw [on]
      apply Classical.byContradiction
      intro nz
      obtain ⟨m,z,_⟩ := a.shiftUsed nz
      exact inK ⟨groundLine a.phase.even z,d.below _ m⟩
    rw [ite_eq_right inD]
    apply Classical.byContradiction
    intro nz
    obtain ⟨m,z,_⟩ := a.shiftUsed nz
    exact inD ((slot i).mpr ⟨groundLine a.phase.even z,m⟩).2
  rw [deltaBudContact a d.key]
  exact a.shiftEnc d.key

end PortChart.Exit.Reopen.Gauge

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel}

variable {z : Disc} [LE P] {sc : Scalars P}
open ParityPriceRead (Enc)
open ParityRoute (code)
open PortChartRebase (Thin)

variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem untouchedRealContact (a : h.Contact sc u) (on : x∈ends (graph u))
    (off : x∉h.board.R++h.board.Z) : (reserve h.board).p x = h.ledger.p x := by
  have u := Desk.realAxis (a:=h.front.desk) (a.phase.base.armed.ready.table.part.subset on)
  apply Heritage.steady a.annotation a.capital (((decks h).1.append (decks h).2).subset u)
  exact fun m=>off (a.selectedReal.mpr ⟨on,a.exact.2.2.1.mem_iff.mpr m⟩)

theorem shortCodeContact (a : h.Contact sc u) (mk : k∈h.board.cs) (t : Ground u h.ledger k l)
    (inL : 2*l∈h.board.R++h.board.Z) (inR : 2*l+1∈h.board.R++h.board.Z) :
    Enc sc (h.ledger.p (2*l)+h.ledger.p (2*l+1))
      (code (ParityGrowth.digit l (h.shiftDigits k l)) (List.range (grand u))) := by
  have bound := realBound a.phase.even t.1
  have e : 2*l/2=l := by omega
  have n : l<grand u := by omega
  have hit : 2*l∈h.cutReal k := List.mem_filter.mpr ⟨inL,(a.realZone t.1).trans t.2⟩
  have choose : h.shiftDigits k l=coeff h.board.B l := ite_eq_left hit
  have shift : coeff h.board.B' l = -h.shiftDigits k l := by
    have x := a.shiftTurn t.1 t.2
    rw [choose,ite_eq_right (liveCoeff _ _)] at x
    rw [choose]
    exact x
  have idle := quietAfterContact a mk l (by rw [pointwiseContact a mk];exact t)
  have old := a.vault.ordinary a.phase.even bound (by rw [e];exact idle)
  have mate : ForestLine.mate (2*l)=2*l+1 := by unfold ForestLine.mate;omega
  rw [mate,e] at old
  change Enc sc (h.board.signed (2*l)+h.board.signed (2*l+1))
    (code (ParityGrowth.digit l (coeff h.board.B' l)) (List.range (grand u))) at old
  rw [a.flipped inL,a.flipped inR,shift] at old
  have back := ParityPriceRead.neg sc old
  have val : ∀ a₀ : Int,code (ParityGrowth.digit l a₀) (List.range (grand u))=a₀*32^l := by
    intro a₀
    rw [List.range_eq_range']
    have z := ParityPriceDigits.digit l _ 0 a₀ n
    simp only [Nat.zero_add] at z
    exact z
  rw [val,Int.neg_mul,Int.neg_neg] at back
  rw [val]
  have dif : ∀ x y : Lex P,-(-x+ -y)=x+y := by intros;grind only
  rw [dif] at back
  exact back

theorem shortMoveContact (a : h.Contact sc u) (mk : k∈h.board.cs) (t : Ground u h.ledger k l)
    (z : Disc) :
    let z₁ := z.turn (h.shiftDigits k)
    Enc sc (h.ledger.p (point l (!z.parity l))-
      (reserve h.board).p (point l (!z₁.parity l)))
      (code (ParityGrowth.digit l (h.shiftDigits k l)) (List.range (grand u))) := by
  have bound := realBound a.phase.even t.1
  have e : ParityCode.pair l∈graph u := PortLaunch.fullPair a.phase.even (by omega)
  have both : 2*l∈h.board.R++h.board.Z ↔ 2*l+1∈h.board.R++h.board.Z :=
    notSplit (a.interiorPair mk e ((a.realZone t.1).trans t.2)).2.1
  have digit := chosenDigitContact (k:=k) a t.1
  dsimp only [Disc.turn]
  by_cases yes : 2*l∈h.board.R++h.board.Z
  · rw [ite_eq_left ⟨yes,t.2⟩] at digit
    rw [ite_eq_right (show h.shiftDigits k l≠0 by rw [digit];exact liveCoeff _ _)]
    have p := shortCodeContact a mk t yes (both.mp yes)
    have eq : h.ledger.p (point l (!z.parity l))-
        (reserve h.board).p (point l (!(!z.parity l))) =
        h.ledger.p (2*l)+h.ledger.p (2*l+1) := by
      have L : (reserve h.board).p (2*l)= -h.ledger.p (2*l) := a.flipped yes
      have R : (reserve h.board).p (2*l+1)= -h.ledger.p (2*l+1) := a.flipped (both.mp yes)
      cases v : z.parity l <;> simp [point] <;> grind only
    rw [eq]
    exact p
  rw [ite_eq_right (fun p=>yes p.1)] at digit
  have off : 2*l+1∉h.board.R++h.board.Z := fun m=>yes (both.mpr m)
  have role : (reserve h.board).p (point l (!z.parity l))=h.ledger.p (point l (!z.parity l)) := by
    unfold point
    split
    · exact untouchedRealContact a t.1 yes
    exact untouchedRealContact a (bothEnds e).2 off
  have zero : ParityGrowth.digit l 0=fun _=>0 := by
    funext i;simp [ParityGrowth.digit]
  rw [ite_eq_left digit,role,digit,zero,PortChartRebase.zeroCode]
  change (_:Lex P).aux=_
  rw [IntModule.zero_zsmul]
  have eq : ∀ x : Lex P,x-x+(x-x)=0 := by intros;grind only
  rw [eq]
  rfl

theorem rotateSimpleContact (a : h.Contact sc u) (mk : k∈h.board.cs)
    (v : Bearings sc u h.board.B h.ledger k z)
    (t : Plain u (reserve h.board) k l) :
    let w₁ := reserve h.board
    let z₁ := z.turn (h.shiftDigits k)
    z₁.wheel.use (2*l) ∧ (∀i,z₁.wheel.Slot (Ground u w₁ k) (2*l) i ↔ i=l) ∧
    Charge u w₁ k z₁ sc (2*l) (point l (!z₁.parity l)) := by
  have old := simpleSideContact a mk t
  obtain ⟨use,slot,fee⟩ := v.plain _ old
  dsimp only
  rw [pointwiseContact a mk]
  refine ⟨use,slot,rotateChargeContact a mk fee (ParityGrowth.digit l (h.shiftDigits k l)) ?_
    (shortMoveContact a mk old.1 z)⟩
  intro i
  by_cases eq : i=l
  · subst i
    rw [ParityGrowth.digit,ite_eq_left rfl,ite_eq_left ((slot _).mpr rfl).2]
  rw [ParityGrowth.digit,ite_eq_right eq]
  split
  next own =>
    apply Classical.byContradiction
    intro nz
    have ne : h.shiftDigits k i≠0 := Ne.symm nz
    obtain ⟨m,z,_⟩ := a.shiftUsed ne
    exact eq ((slot i).mp ⟨⟨groundLine a.phase.even z,m⟩,own⟩)
  rfl

theorem Positioned.turnedContact (v : Positioned sc u h.front.desk.shelf h.ledger k z)
    (a : h.Contact sc u) (busy : h.Busy u) (m : k∈h.board.new) :
    Bearings sc u h.board.B' (reserve h.board) k (z.turn (h.shiftDigits k)) :=
  ⟨rotateChartContact a m busy v.fact v.exposed,rotateTotalContact a (a.visitedFee m).1 v.fact,
    fun _ c=>rotateMarkedContact a (a.visitedFee m).1 v.fact c,
    fun _ p=>rotateSimpleContact a (a.visitedFee m).1 v.fact p⟩

theorem positionedWordsContact (a : h.Contact sc u) (busy : h.Busy u)
    (old : PositionedAll sc u h.front.desk.shelf h.ledger) :
    NewWords sc u h routes := by
  apply chartWordsContact a busy
  intro k m
  obtain ⟨z,t⟩ := old k (a.visitedFee m).1
  exact ⟨_,t.turnedContact a busy m⟩

theorem positionedRestartContact (a : h.Contact sc u) (busy : h.Busy u)
    (old : PositionedAll sc u h.front.desk.shelf h.ledger)
    (entries : ∀ k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k) :
    let g := post h routes
    let f := stage u g (reserve h.board) h.front.desk.s.origin (nextRoutes h routes)
    Station sc u f (reserve h.board) ∧ Free u f.desk f.mark ∧ Roots sc u f ∧ g.B=h.board.B' ∧
      Tour sc u (reserve h.board) (selector h) (rack h.board) g (reserve h.board).cs.reverse :=
  Heritage.reenterContact a busy entries (positionedWordsContact a busy old)

end PortChart.Exit.Reopen.Gauge

namespace PortChart.Street.Wheel
open Lean.Grind ForestChain PortChartRebase ParityPrice ParityCode ParityRoute
variable {c : Wheel} {ls : List Nat} {σ τ : Nat→Int} {A : Nat→Prop}

end PortChart.Street.Wheel

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ForestLine.Executable Heritage PortChart.Street
open PortController (grand)
open ParityRoute (small)
open ParityPeelPass
open ForestLine (coeff)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w v : Books P}
  {h : Harvest F P} {Z : Disc} {k : Nat} {g g' : Tray F} {routes : MapBook}

theorem unshiftedContact (a : h.Contact sc u) (mk : k∈h.board.old) :
    h.shiftDigits k=fun _=>0 := by
  funext i
  unfold Harvest.shiftDigits
  apply ite_eq_right
  intro e
  obtain ⟨inR,mask⟩ := List.mem_filter.mp e
  have grounded := (a.selectedReal.mp inR).1
  have yes := (a.realZone grounded).symm.trans mask
  exact (sharedSiteContact a mk yes).2
    ((List.mem_append.mp inR).elim
      (fun h=>List.mem_append_left _ (List.mem_append_left _ h))
      (fun h=>List.mem_append_right _ (List.mem_append_left _ h)))

theorem inheritedPositionContact (a : h.Contact sc u) (mk : k∈h.board.old)
    (old : Positioned sc u h.front.desk.shelf h.ledger k Z) :
    Positioned sc u (rack h.board) (reserve h.board) k Z := by
  have m : k∈h.board.cs := a.annotation.all.subset (List.mem_append_left _ mk)
  have all : ∀i,Ground u h.ledger k i→coeff h.front.desk.shelf.B i=coeff (rack h.board).B i :=
    fun i p=>(Heritage.signContact a mk p.2).symm
  have shape := pointwiseContact a m
  have chart : Z.wheel.Chart (List.range (grand u)) (coeff (rack h.board).B)
      (Ground u (reserve h.board) k) := by
    rw [shape]
    exact old.fact.chart.rename all (smallCoeff _)
  have zero : Z.turn (h.shiftDigits k)=Z := by rw [unshiftedContact a mk,turnZero]
  refine ⟨⟨chart,?_,?_,?_⟩,?_⟩
  · have p := rotateTotalContact a m old.fact
    rw [zero] at p
    exact p
  · intro j child
    have p := rotateMarkedContact a m old.fact child
    rw [zero] at p
    exact p
  · intro i plain
    have p := rotateSimpleContact a m old.fact plain
    rw [zero] at p
    exact p
  intro i inn ex
  have on : h.ledger.sets k i=true := (sameMaskContact a mk) ▸ inn
  have x := old.exposed i on (exposedBeforeContact a mk inn ex)
  unfold Admits at x ⊢
  rw [shape,stableHContact a mk on,fixedStartContact a mk]
  exact x.rename all

theorem reentryRuleContact (a : h.Contact sc u) (busy : h.Busy u)
    (entries : ∀k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k)
    (positions : PositionedAll sc u h.front.desk.shelf h.ledger) :
    Rule sc u (reserve h.board) (selector h) (rack h.board)
      (ReentryFit sc u (reserve h.board) (nextRoutes h routes)) := by
  intro g k ks reach v m children
  change k∈(h.board.old++h.board.new).reverse at m
  rcases List.mem_append.mp (List.mem_reverse.mp m) with mk|mk
  · obtain ⟨Z,p⟩ := positions _ (Heritage.labelContact a mk)
    rw [(untouchedContact a mk reach).2]
    exact ⟨inheritedContact a mk (entries _ (Heritage.labelContact a mk)) (oldRoutesContact a routes mk),
      Z,inheritedPositionContact a mk p⟩
  obtain ⟨r,choice,pivot,edit⟩ := touchesContact a busy mk reach
  have spec := generatedContact a routes reach choice
  have kids : ∀j,Child (reserve h.board) j k→Settled sc u g (reserve h.board) (nextRoutes h routes) j :=
    fun j child=>(children j child.key child.ne child.below).1
  have same : g.B=h.board.B' := by
    obtain ⟨xs,_,rfl⟩ := reach
    exact (tour a.vault (selector h) xs).realB
  obtain ⟨Z,p⟩ := positions k (a.visitedFee mk).1
  have bw := p.turnedContact a busy mk
  have idle := quietAfterContact a (a.visitedFee mk).1
  rw [←same] at bw idle
  obtain ⟨loc,cert⟩ := bw.selected v pivot a.phase.even idle kids (inZoneContact a busy mk) spec
  rw [edit]
  have basis := (done v pivot).1.realB
  refine ⟨⟨basis.symm ▸ loc,covered v pivot kids spec⟩,Z.turn (h.shiftDigits k),?_⟩
  refine ⟨by rw [basis];exact bw,?_⟩
  intro i mi exposed
  rw [basis]
  exact cert i (covered v pivot kids spec i mi exposed)

theorem positionedReentryContact (a : h.Contact sc u) (busy : h.Busy u)
    (entries : ∀k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k)
    (positions : PositionedAll sc u h.front.desk.shelf h.ledger) :
    PositionedAll sc u (post h routes) (reserve h.board) := by
  intro k m
  rw [postEq]
  exact (certify a.vault reentryStable (reentryRuleContact a busy entries positions) k m).2

end PortChart.Exit.Reopen.Gauge

#print axioms PortChart.Exit.Reopen.Gauge.Docket.originalContact
#print axioms PortChart.Exit.Reopen.Gauge.feesContact
#print axioms PortChart.Exit.Reopen.Gauge.alignedContact
#print axioms PortChart.Exit.Reopen.Gauge.sameTipContact
#print axioms PortChart.Exit.Reopen.Gauge.samePriceContact
#print axioms PortChart.Exit.Reopen.Gauge.startAtContact
#print axioms PortChart.Exit.Reopen.Gauge.deltaStartContact
#print axioms PortChart.Exit.Reopen.Gauge.deltaTipContact
#print axioms PortChart.Exit.Reopen.Gauge.quietAfterContact
#print axioms PortChart.Exit.Reopen.Gauge.chartWordsContact
#print axioms PortChart.Exit.Reopen.Gauge.pointwiseContact
#print axioms PortChart.Exit.Reopen.Gauge.simpleSideContact
#print axioms PortChart.Exit.Reopen.Gauge.rotateChartContact
#print axioms PortChart.Exit.Reopen.Gauge.rotateTotalContact
#print axioms PortChart.Exit.Reopen.Gauge.rotateChargeContact
#print axioms PortChart.Exit.Reopen.Gauge.deltaBudContact
#print axioms PortChart.Exit.Reopen.Gauge.chosenDigitContact
#print axioms PortChart.Exit.Reopen.Gauge.rotateMarkedContact
#print axioms PortChart.Exit.Reopen.Gauge.untouchedRealContact
#print axioms PortChart.Exit.Reopen.Gauge.shortCodeContact
#print axioms PortChart.Exit.Reopen.Gauge.shortMoveContact
#print axioms PortChart.Exit.Reopen.Gauge.rotateSimpleContact
#print axioms PortChart.Exit.Reopen.Gauge.Positioned.turnedContact
#print axioms PortChart.Exit.Reopen.Gauge.positionedWordsContact
#print axioms PortChart.Exit.Reopen.Gauge.positionedRestartContact
#print axioms PortChart.Exit.Reopen.Gauge.unshiftedContact
#print axioms PortChart.Exit.Reopen.Gauge.inheritedPositionContact
#print axioms PortChart.Exit.Reopen.Gauge.reentryRuleContact
#print axioms PortChart.Exit.Reopen.Gauge.positionedReentryContact
