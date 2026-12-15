import PortChartContactFoundation
import PortChartVisitedSlots
import PortChartVisitedPay
import PortChartOccupied
import PortChartShiftPrice

set_option linter.unusedSectionVars false

/-!
# Signed, traversal-independent Pay transport

The contact proofs below use the same cut, table and gauge operations
as the forward-only development but need no forward traversal witness.
-/

namespace PortChart.Exit
open Lean.Grind ParityBR ParityRank ParityBridge ParityCode ParityPrice
  ParityLayout ParityBud ParityTight ParityOptimal ForestLine.Executable
  ParityGateSum ParityPeelPass ParityConnectSlots ParityConnectGate
  SinglePortStart PortController
variable {F P : Type} {u : Input F P} {s : Frontline F P}
  {w : Books P} {i j x y k : Nat} {L : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}

variable {b : Proposal F (Lex P)}

theorem Harvest.Contact.visited (a : h.Contact sc u) :
    h.ledger.Visits h.walk :=
  a.cards.saved.walkWord a.phase.base.armed.ready.live a.collision

theorem Harvest.Contact.usedSlots (a : h.Contact sc u) :
    (h.board.new.map (fun k=>(h.ledger.link k).1)).Perm h.board.U ∧
    (h.board.new.map (fun k=>(h.ledger.link k).2)).Perm h.board.W := by
  let w := h.ledger
  let b := h.board
  have sel : b.new = (w.cs.filter (fun k => decide ((w.link k).1∈h.walk))).reverse := by
    change w.cs.reverse.filter (fun k=>decide ((w.link k).1∈h.walk ∧ w.q k≠0)) = _
    rw [List.filter_reverse]
    apply congrArg List.reverse
    apply List.filter_congr
    intro k mk
    have ne : w.q k ≠ 0 := fun e=>(a.paid k mk).2 (by change w.q k ≤ 0;rw [e];exact Std.le_refl _)
    by_cases e : (w.link k).1 ∈ h.walk
    · exact (decide_eq_true ⟨e,ne⟩).trans (decide_eq_true e).symm
    exact (decide_eq_false (fun bad=>e bad.1)).trans (decide_eq_false e).symm
  obtain ⟨r,c,_⟩ := a.visited.subLists a.phase.base.escrow.toNetwork
  change (b.new.map _).Perm (ParityBare.take h.front.desk.shelf.D h.walk) ∧
    (b.new.map _).Perm (ParityBare.take h.front.desk.shelf.E h.walk)
  rw [r,c,sel]
  exact ⟨(List.reverse_perm _).map _,(List.reverse_perm _).map _⟩

theorem Harvest.Contact.visitedFee (a : h.Contact sc u) (m : k∈h.board.new) :
    k∈h.board.cs ∧ 0<h.board.p k ∧
      pop (h.board.zones k) (h.board.X++h.board.Y)%2=1 := by
  obtain ⟨hm,p,ne⟩ := (a.annotation.scan.select _).mp m
  exact ⟨hm,p,a.annotation.scan.odd _ hm p ne⟩

theorem Harvest.Contact.oldCharge (a : h.Contact sc u) :
    price h.board.a h.board.U + price h.board.a h.board.W =
      price h.board.p h.board.new := by
  rw [←price_perm _ a.usedSlots.1,←price_perm _ a.usedSlots.2]
  exact pricePairs _ _ _ _ (fun k m=>a.phase.base.escrow.due k (a.visitedFee m).1)

theorem Harvest.Contact.newCharge (a : h.Contact sc u) :
    price h.board.signed h.board.T + price h.board.signed h.board.C =
      price h.board.p h.board.new := by
  rw [←(freshRows h.board).1,←(freshRows h.board).2]
  exact pricePairs _ _ _ _ (fun k m=>a.capital.df3 k (a.visitedFee m).1)

omit [LT P] [Std.LawfulOrderLT P] in
theorem Harvest.Contact.dummyFree (a : h.Contact sc u) :
    ParityRank.Free h.board.M (h.board.D++h.board.U) (h.board.E++h.board.W) :=
  (Escrow.relabel h.ledger a.phase.base.armed.ready.table h.walk).pivot

theorem Harvest.Contact.originalMatch (a : h.Contact sc u) :
    Match (h.ledger.reservedGraph h.front.desk)
      (fun i=>i∈h.board.X++h.board.Y) h.board.matching := by
  obtain ⟨m,hm,_⟩ := a.cards.justOne a.phase.base.escrow a.phase.base.armed.ready a.collision a.distinct
  have nd := a.exact.2.2.2.1
  exact ParityTight.promote a.annotation.d nd hm
    ((ParityAugment.identify a.annotation.plan.exactSupport).mpr
      (ParityNonzero.as_match nd a.annotation.only.1))

theorem Harvest.Contact.pathCost (a : h.Contact sc u) :
    price h.board.a (h.board.X++h.board.Y)=price h.board.p h.board.new := by
  let b := h.board
  have nd := a.exact.2.2.2.1
  obtain ⟨es,ep,am⟩ := enumerate nd a.originalMatch
  obtain ⟨bind,cap⟩ := tight_cost a.annotation.d nd a.originalMatch
    (forget a.annotation.d a.originalMatch) ep am ep am
  have val := eq_edges a.annotation.d.h _ bind
  rw [price_perm _ ep] at val
  refine val.symm.trans (Eq.trans ?_ (chargeWires (L:=b.new) b.p b.amount b.active
    (fun _ m=>a.annotation.fee (a.visitedFee m).1)))
  apply equal_cost a.annotation.d.nonneg
  intro k mk pos
  have fe := cap k mk pos
  have par := crossing_parity (a.annotation.d.S k) es
  rw [pop_perm _ ep] at par
  have co := a.annotation.plan.cover k mk pos
  change ParityBud.crosses (a.annotation.d.S k) es =
    ParityBud.crosses (a.annotation.d.S k) (wires b.newGates)
  rw [co]
  exact (Nat.mod_eq_of_lt (show ParityBud.crosses (a.annotation.d.S k) es < 2 by omega)).symm.trans par

theorem Harvest.Contact.realCost (a : h.Contact sc u) :
    price h.board.a (h.board.R++h.board.Z)=0 := by
  have v := a.pathCost
  rw [Proposal.X,Proposal.Y,price_append,price_append,price_append] at v
  rw [price_append]
  have z := a.oldCharge
  grind

end PortChart.Exit

namespace PortChart.Exit
open Lean.Grind ParityBR ParityRank ParityBridge ParityCode ParityPrice
  ParityLayout ParityBud ParityTight ParityOptimal ForestLine.Executable
  ParityGateSum ParityPeelPass ParityConnectSlots ParityConnectGate
  SinglePortStart PortController
variable {F P : Type} {u : Input F P} {s : Frontline F P}
  {w : Books P} {i j x y k : Nat} {L : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}

theorem Harvest.Contact.flipped (a : h.Contact sc u) (mi : i∈h.board.R++h.board.Z) :
    h.board.signed i= -h.board.a i := by
  let b := h.board
  have sides := ParityAugPrice.on_path a.annotation.d a.annotation.plan
  have enter : b.Z ⊆ b.N := a.annotation.plan.labels.inside
  have nd := List.nodup_append.mp a.annotation.postNd
  have old : i∈b.beforeRows++b.beforeCols := by
    rcases List.mem_append.mp mi with m|m
    · exact List.mem_append_left _ (sides.1 (List.mem_append_left _ m))
    exact List.mem_append_right _ (sides.2 (List.mem_append_left _ m))
  change b.signed i = -b.a i
  rw [Proposal.signed,Proposal.prices,ParityDecode.signed,ParityPivotDual.col,a.capital.same i old]
  rcases List.mem_append.mp mi with m|m
  · have before : i∈b.src := List.mem_append_left _ (sides.1 (List.mem_append_left _ m))
    have after : i∈b.cols := List.mem_append_left _ (List.mem_append_right _ m)
    have off : i∉b.rows := fun q=>nd.2.2 _ q _ after rfl
    rw [ite_eq_right off,ite_eq_left before]
  have after : i∈b.rows := List.mem_append_left _ (a.annotation.plan.labels.new.mem_iff.mpr
    (List.mem_append_right _ m))
  have off : i∉b.src := a.annotation.plan.labels.sep _ (List.mem_append_left _ (enter m))
  rw [ite_eq_left after,ite_eq_right off]

theorem Harvest.Contact.finalSlots (a : h.Contact sc u) :
    (h.board.old++h.board.new).map (fun k=>(h.board.active k).row) = h.board.dummyRows ∧
    (h.board.old++h.board.new).map (fun k=>(h.board.active k).col) = h.board.dummyCols := by
  let b := h.board
  have left : b.gates.map Gate.row = b.dummyRows := by
    rw [Proposal.gates,List.map_append];exact congrArg (fun xs=>xs++b.T) a.annotation.labels.rows
  have right : b.gates.map Gate.col = b.dummyCols := by
    rw [Proposal.gates,List.map_append];exact congrArg (fun xs=>xs++b.C) a.annotation.labels.cols
  rw [a.annotation.gates,List.map_map] at left right
  exact ⟨left,right⟩

theorem Harvest.Contact.visitedPay (a : h.Contact sc u) :
    let b := h.board
    price b.signed ((b.Z++b.dummyRows)++(b.R++b.dummyCols))=price b.p b.cs := by
  let b := h.board
  have total : price b.signed (b.R++b.Z)=0 := by
    exact (reverseSigned (L:=b.R++b.Z) (fun _ m=>a.flipped m)).trans (by rw [a.realCost];grind)
  have charges : price b.signed b.dummyRows + price b.signed b.dummyCols = price b.p b.cs := by
    rw [←a.finalSlots.1,←a.finalSlots.2,←price_perm _ a.annotation.all]
    exact pricePairs _ _ _ _ (fun k m=>a.capital.df3 k (a.annotation.all.subset m))
  dsimp only
  rw [price_append] at total
  change price b.signed ((b.Z++b.dummyRows)++(b.R++b.dummyCols))=_
  rw [price_append,price_append,price_append,←charges]
  grind

theorem Harvest.Contact.realEven (a : h.Contact sc u) (mk : k∈h.board.cs) :
    pop (h.board.zones k) (h.board.R++h.board.Z)%2=0 := by
  let b := h.board
  let v := a.phase.base.escrow.toNetwork
  have nd := a.annotation.all.nodup_iff.mpr a.annotation.ids
  have on : (pop (b.zones k) b.U+pop (b.zones k) b.W)%2 = if k∈b.new then 1 else 0 := by
    rw [←pop_perm _ a.usedSlots.1,←pop_perm _ a.usedSlots.2]
    apply parityPairs _ _ _ (List.nodup_append.mp nd).2.1
    intro i mi
    have ci : i∈h.ledger.cs := (a.visitedFee mi).1
    change h.ledger.zones h.front.desk.vacant k (h.ledger.link i).1 ≠
      h.ledger.zones h.front.desk.vacant k (h.ledger.link i).2 ↔ _
    rw [h.ledger.oldZone (a:=h.front.desk) (v.axes ci).1,
      h.ledger.oldZone (a:=h.front.desk) (v.axes ci).2]
    exact v.own k mk i ci
  have odd : pop (b.zones k) (b.X++b.Y)%2 = if k∈b.new then 1 else 0 := by
    split
    next m => exact (a.visitedFee m).2.2
    next n =>
      have mem := a.annotation.all.mem_iff.mpr mk
      rw [a.annotation.scan.missed k ((List.mem_append.mp mem).resolve_right n)]
  simp only [Proposal.X,Proposal.Y,pop_append] at odd
  change pop (b.zones k) (b.R++b.Z)%2=0
  rw [pop_append]
  omega

theorem Harvest.Contact.visitedOdd (a : h.Contact sc u) (mk : k∈h.board.cs) :
    let b := h.board
    pop (b.zones k) ((b.Z++b.dummyRows)++(b.R++b.dummyCols))%2=1 := by
  let b := h.board
  have nd := a.annotation.all.nodup_iff.mpr a.annotation.ids
  have odd : (pop (b.zones k) b.dummyRows+pop (b.zones k) b.dummyCols)%2=1 := by
    rw [←a.finalSlots.1,←a.finalSlots.2,
      parityPairs (k:=k) _ _ _ nd (fun i mi=>splitKey (a.annotation.indexed
        (a.annotation.all.subset mi)).2 mk),ite_eq_left (a.annotation.all.mem_iff.mpr mk)]
  have even := a.realEven mk
  rw [pop_append] at even
  change pop (b.zones k) ((b.Z++b.dummyRows)++(b.R++b.dummyCols))%2=1
  change (pop (b.zones k) b.R+pop (b.zones k) b.Z)%2=0 at even
  rw [pop_append,pop_append,pop_append]
  omega

end PortChart.Exit

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR ParityBRUnique ParitySenderCuts
variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}

variable {T : TensorBlocks.Table} {program : Cmd} {D : Job F P} {y₀ : Ctrl F P}
omit [LT P] [Std.LawfulOrderLT P] in
theorem Harvest.Contact.selectedReal (a : h.Contact sc u) :
    i∈h.board.R++h.board.Z ↔ i∈ends (graph u) ∧ i∈h.walk := by
  change i∈take h.front.desk.shelf.B h.walk++take h.front.desk.shelf.N h.walk ↔ _
  rw [a.phase.base.armed.ready.table.part.mem_iff]
  simp only [take,List.mem_filter,decide_eq_true_eq,List.mem_append]
  grind only

omit [LT P] [Std.LawfulOrderLT P] in
theorem Harvest.Contact.realZone (a : h.Contact sc u) (mi : i∈ends (graph u)) :
    h.board.zones k i = h.ledger.sets k i :=
  h.ledger.oldZone (a:=h.front.desk)
    (Desk.realAxis (a.phase.base.armed.ready.table.part.subset mi)) k

theorem Harvest.Contact.occupied (a : h.Contact sc u) (busy : h.Busy u)
    (mk : k∈h.board.new) : h.cutReal k ≠ [] := by
  have m : k∈h.ledger.cs := (a.visitedFee mk).1
  have first : (h.ledger.link k).1∈h.walk := by
    change k∈ h.ledger.cs.reverse.filter
      (fun k=>decide ((h.ledger.link k).1∈h.walk ∧ h.ledger.q k≠0)) at mk
    exact (_root_.of_decide_eq_true (List.mem_filter.mp mk).2).1
  have ne := (a.visited.crosses a.phase.base.escrow.toNetwork m).mpr first
  intro eq
  apply ne
  apply (ParityTight.zero _).mpr
  intro i mi inside
  obtain ⟨j,mj,g,z⟩ := busy i mi
  exact (List.filter_eq_nil_iff.mp eq) _ (a.selectedReal.mpr ⟨g,mj⟩)
    ((a.realZone g).trans (z k m inside))

variable {e : Nat×Nat}

theorem Harvest.Contact.interiorPair (a : h.Contact sc u) (mk : k∈h.board.cs)
    (me : e∈graph u) (inside : h.board.zones k e.1=true) :
    single h.board.B e=false ∧ single (h.board.R++h.board.Z) e=false ∧
    single h.board.B' e=false := by
  have quiet : single h.board.B e=false := by
    apply Bool.eq_false_iff.mpr
    intro one
    have off := a.phase.base.ports.unmarked a.phase.base.escrow.toNetwork
      (a.phase.free _ me one) mk
    exact Bool.false_ne_true (off.symm.trans ((a.realZone (bothEnds me).1).symm.trans inside))
  have full : single (h.board.R++h.board.Z) e=false := by
    obtain ⟨x,y,_,eq,l,r⟩ := (a.cards.twoLess a.phase.base.escrow a.phase.base.armed.ready
      a.collision a.distinct).1
    change (graph u).filter (single (h.board.R++h.board.Z)) = [x,y] at eq
    apply Bool.eq_false_iff.mpr
    intro one
    have here : e∈(graph u).filter (single (h.board.R++h.board.Z)) :=
      List.mem_filter.mpr ⟨me,one⟩
    rw [eq] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl|rfl
    · exact Bool.false_ne_true (quiet.symm.trans l)
    exact Bool.false_ne_true (quiet.symm.trans r)
  exact ⟨quiet,full,by rw [toggle_pair a.annotation.plan.labels,quiet,full];rfl⟩

theorem Harvest.Contact.closedPairs (a : h.Contact sc u) (mk : k∈h.board.cs)
    (me : e∈graph u) : e.1∈h.cutReal k ↔ e.2∈h.cutReal k := by
  have same : h.board.zones k e.1=h.board.zones k e.2 := by
    rw [a.realZone (bothEnds me).1,a.realZone (bothEnds me).2]
    exact a.phase.base.escrow.toNetwork.real k mk e me
  simp only [Harvest.cutReal,List.mem_filter,←same]
  by_cases yes : h.board.zones k e.1=true
  · rw [notSplit (a.interiorPair mk me yes).2.1]
  simp [yes]

theorem Harvest.Contact.paidPair (a : h.Contact sc u) (mk : k∈h.board.cs)
    (me : e∈graph u) (m : e.1∈h.cutReal k) :
    h.board.signed e.1 + h.board.signed e.2 = tagged sc u e ∨
    h.board.signed e.1 + h.board.signed e.2 = -tagged sc u e := by
  have after := notSplit (a.interiorPair mk me (List.mem_filter.mp m).2).2.2
  have rows : e.1∈h.board.rows ↔ e.2∈h.board.rows :=
    (rackRows h.board).mem_iff.symm.trans ((a.vault.realRow (bothEnds me).1).trans
      (after.trans ((a.vault.realRow (bothEnds me).2).symm.trans (rackRows h.board).mem_iff)))
  have c := a.df1 _ me
  simp only [ParityPivotDual.col,rows] at c
  split at c <;> grind only

theorem Harvest.Contact.visitedNonzero (a : h.Contact sc u) (busy : h.Busy u)
    (mk : k∈h.board.new) :
    price h.board.signed ((h.board.R++h.board.Z).filter (h.board.zones k)) ≠ 0 := by
  have m := (a.visitedFee mk).1
  have nd : (h.board.R++h.board.Z).Nodup :=
    ((List.sublist_append_left _ _).append (List.sublist_append_left _ _)).nodup a.exact.2.2.2.1
  exact PortChartClosedPrice.nonzero a.phase.even (List.filter_sublist.nodup nd) (a.occupied busy mk)
    (fun _ x=>(a.selectedReal.mp (List.mem_filter.mp x).1).1)
    (fun _ me=>a.closedPairs m me) (fun _ me=>a.paidPair m me)

end PortChart.Exit

namespace PortChartClosedPrice
open Lean.Grind ParityCode ParityPrice ParityBud
open PortChart.Exit (graph)
open PortController (tagged grand)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000

variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {p : Nat→Lex P} {L : List Nat}

end PortChartClosedPrice

namespace PortChart.Exit
open Lean.Grind ParityCode ParityMachine ParityPrice ParityBud ParityBR ParityBridge
open ParityDefect (toggle)
open ParityGrowth (sign)
open PortController (tagged grand)
open ForestLine.Executable
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {sc : Scalars P} {h : Harvest F P} {k : Nat}

theorem Harvest.Contact.shiftEnc (a : h.Contact sc u) (mk : k∈h.board.cs) :
    ParityPriceRead.Enc sc (price h.board.a (h.cutReal k))
      (ParityRoute.code (h.shiftDigits k) (List.range (grand u))) := by
  have nd : (h.board.R++h.board.Z).Nodup :=
    ((List.sublist_append_left _ _).append (List.sublist_append_left _ _)).nodup a.exact.2.2.2.1
  apply PortChartClosedPrice.encoded (a:=fun i=>sign h.board.B (2*i)) a.phase.even
    (List.filter_sublist.nodup nd) (fun _ x=>(a.selectedReal.mp (List.mem_filter.mp x).1).1)
    (fun _ me=>a.closedPairs mk me)
  intro i cap hit
  let e := pair i
  have eon : e∈graph u := PortChartClosedPrice.pairOn a.phase.even cap
  have both := a.closedPairs mk eon
  have fits : e.1∈h.cutReal k := hit
  have other := both.mp fits
  have z1 := (List.mem_filter.mp fits).1
  have z2 := (List.mem_filter.mp other).1
  have flip₁ := a.flipped z1
  have flip₂ := a.flipped z2
  have ff := a.df1 _ eon
  have normal := notSplit (a.interiorPair mk eon (List.mem_filter.mp fits).2).2.2
  have old : e.1∈h.board.rows ↔ e.1∉h.board.B := by
    rw [←(rackRows h.board).mem_iff,a.vault.realRow (bothEnds eon).1]
    change e.1∈h.board.B' ↔ e.1∉h.board.B
    have j := toggle a.annotation.plan.labels e.1
    change decide (e.1∈h.board.B') = (decide (e.1∈h.board.B) ^^ decide (e.1∈h.board.R++h.board.Z)) at j
    rw [decide_eq_true z1] at j
    by_cases pre : e.1∈h.board.B <;> by_cases post : e.1∈h.board.B' <;> simp [pre,post] at j ⊢
  have rowSame : e.1∈h.board.rows ↔ e.2∈h.board.rows :=
    (rackRows h.board).mem_iff.symm.trans ((a.vault.realRow (bothEnds eon).1).trans
      (normal.trans ((a.vault.realRow (bothEnds eon).2).symm.trans (rackRows h.board).mem_iff)))
  have just : (tagged sc u e).aux=tag sc i := by
    simp only [tagged,e,ParityCode.pair,show 2*i/2=i by omega]
  change (h.board.a e.1+h.board.a e.2).aux=(32^i*sign h.board.B e.1) • sc.unitW
  by_cases m : e.1∈h.board.B
  · have n₁ : e.1∉h.board.rows := fun rw=>old.mp rw m
    have n₂ : e.2∉h.board.rows := fun rw=>n₁ (rowSame.mpr rw)
    simp only [ParityPivotDual.col,ite_eq_right n₁,ite_eq_right n₂,flip₁,flip₂] at ff
    have v : h.board.a e.1+h.board.a e.2= -tagged sc u e := by grind
    rw [v,sign,ite_eq_left m]
    change -(tagged sc u e).aux=_
    rw [just,tag,Int.mul_neg,Int.mul_one,IntModule.neg_zsmul]
  · have n₁ := old.mpr m
    have n₂ := rowSame.mp n₁
    simp only [ParityPivotDual.col,ite_eq_left n₁,ite_eq_left n₂,flip₁,flip₂] at ff
    have v : h.board.a e.1+h.board.a e.2=tagged sc u e := by grind
    rw [v,just,tag,sign,ite_eq_right m,Int.mul_one]

theorem Harvest.Contact.shiftTurn (a : h.Contact sc u) {i : Nat}
    (on : 2*i∈ends (graph u)) (inner : h.ledger.sets k (2*i)=true) :
    ForestLine.coeff h.board.B' i =
      if h.shiftDigits k i=0 then ForestLine.coeff h.board.B i else -ForestLine.coeff h.board.B i := by
  have z : h.board.zones k (2*i)=true := (a.realZone on).trans inner
  have valid : 2*i∈h.cutReal k ↔ 2*i∈h.board.R++h.board.Z := by simp [Harvest.cutReal,z]
  have t := toggle a.annotation.plan.labels (2*i)
  change decide (2*i∈h.board.B') = (decide (2*i∈h.board.B) ^^ decide (2*i∈h.board.R++h.board.Z)) at t
  unfold Harvest.shiftDigits ForestLine.coeff
  by_cases chosen : 2*i∈h.cutReal k
  · have sel := valid.mp chosen
    rw [ite_eq_left chosen]
    rw [decide_eq_true sel] at t
    by_cases old : 2*i∈h.board.B
    · have new : 2*i∉h.board.B' := of_decide_eq_false (by simpa [old] using t)
      simp [sign,old,new]
    · have new : 2*i∈h.board.B' := of_decide_eq_true (by simpa [old] using t)
      simp [sign,old,new]
  · have ns := fun m => chosen (valid.mpr m)
    rw [ite_eq_right chosen,ite_eq_left rfl]
    rw [decide_eq_false ns] at t
    have new : 2*i∈h.board.B' ↔ 2*i∈h.board.B := by
      by_cases pre : 2*i∈h.board.B <;> by_cases post : 2*i∈h.board.B' <;> simp [pre,post] at t ⊢
    simp [sign,new]

theorem Harvest.Contact.shiftUsed (a : h.Contact sc u) {i : Nat}
    (nonzero : h.shiftDigits k i≠0) :
    h.ledger.sets k (2*i)=true ∧ i∈List.range (grand u) ∧
      h.shiftDigits k i=ForestLine.coeff h.board.B i := by
  have chosen : 2*i∈h.cutReal k := by
    apply Classical.byContradiction
    intro no
    exact nonzero (ite_eq_right no)
  obtain ⟨on,ins⟩ := List.mem_filter.mp chosen
  have full := (a.selectedReal.mp on).1
  have hi := full
  rw [graph,PortController.fullLabels u a.phase.even,←PortController.totalColumns u a.phase.even,
    List.mem_range] at hi
  exact ⟨(a.realZone full).symm.trans ins,List.mem_range.mpr (by omega),ite_eq_left chosen⟩

theorem Harvest.Contact.shiftThin (a : h.Contact sc u) :
    PortChartRebase.Thin (List.range (grand u)) (ForestLine.coeff h.board.B)
      (fun i=>h.ledger.sets k (2*i)=true) (h.shiftDigits k) :=
  fun _ nonzero=>a.shiftUsed nonzero

end PortChart.Exit

#print axioms PortChart.Exit.Harvest.Contact.visited
#print axioms PortChart.Exit.Harvest.Contact.usedSlots
#print axioms PortChart.Exit.Harvest.Contact.visitedFee
#print axioms PortChart.Exit.Harvest.Contact.oldCharge
#print axioms PortChart.Exit.Harvest.Contact.newCharge
#print axioms PortChart.Exit.Harvest.Contact.dummyFree
#print axioms PortChart.Exit.Harvest.Contact.originalMatch
#print axioms PortChart.Exit.Harvest.Contact.pathCost
#print axioms PortChart.Exit.Harvest.Contact.realCost
#print axioms PortChart.Exit.Harvest.Contact.flipped
#print axioms PortChart.Exit.Harvest.Contact.finalSlots
#print axioms PortChart.Exit.Harvest.Contact.visitedPay
#print axioms PortChart.Exit.Harvest.Contact.realEven
#print axioms PortChart.Exit.Harvest.Contact.visitedOdd
#print axioms PortChart.Exit.Harvest.Contact.selectedReal
#print axioms PortChart.Exit.Harvest.Contact.realZone
#print axioms PortChart.Exit.Harvest.Contact.occupied
#print axioms PortChart.Exit.Harvest.Contact.interiorPair
#print axioms PortChart.Exit.Harvest.Contact.closedPairs
#print axioms PortChart.Exit.Harvest.Contact.paidPair
#print axioms PortChart.Exit.Harvest.Contact.visitedNonzero
#print axioms PortChart.Exit.Harvest.Contact.shiftEnc
#print axioms PortChart.Exit.Harvest.Contact.shiftTurn
#print axioms PortChart.Exit.Harvest.Contact.shiftUsed
#print axioms PortChart.Exit.Harvest.Contact.shiftThin
