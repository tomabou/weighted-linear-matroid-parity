import PortChartRackCollision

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

omit [IntModule P] [Field F] [DecidableEq F] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
     [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem freshRows (b : Proposal F (Lex P)) :
    b.new.map (fun k=>(b.active k).row) = b.T ∧
    b.new.map (fun k=>(b.active k).col) = b.C := by
  simp only [Proposal.T,Proposal.C,Proposal.newGates,ParityConnect.reserved,
    Proposal.active,List.map_map,Function.comp_def,and_self]

theorem Harvest.Sound.visited (a : h.Sound sc u s w) :
    h.ledger.Visits h.walk :=
  a.cards.saved.walkWord a.phase.base.armed.ready.live a.collision

theorem Harvest.Sound.usedSlots (a : h.Sound sc u s w) :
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

theorem Harvest.Sound.visitedFee (a : h.Sound sc u s w) (m : k∈h.board.new) :
    k∈h.board.cs ∧ 0<h.board.p k ∧
      pop (h.board.zones k) (h.board.X++h.board.Y)%2=1 := by
  obtain ⟨hm,p,ne⟩ := (a.annotation.scan.select _).mp m
  exact ⟨hm,p,a.annotation.scan.odd _ hm p ne⟩

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
     [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem pricePairs (p q : Nat→Lex P) (x y : Nat→Nat)
    (h : ∀ k∈L,p (x k)+p (y k) = q k) :
    price p (L.map x)+price p (L.map y) = price q L := by
  induction L with
  | nil => change 0+0=(0:Lex P);grind
  | cons i l ih =>
    have u := h i List.mem_cons_self
    have v := ih (fun _ m=>h _ (List.mem_cons_of_mem _ m))
    change p (x i)+price p (l.map x)+(p (y i)+price p (l.map y)) = q i+price q l
    grind

theorem Harvest.Sound.oldCharge (a : h.Sound sc u s w) :
    price h.board.a h.board.U + price h.board.a h.board.W =
      price h.board.p h.board.new := by
  rw [←price_perm _ a.usedSlots.1,←price_perm _ a.usedSlots.2]
  exact pricePairs _ _ _ _ (fun k m=>a.phase.base.escrow.due k (a.visitedFee m).1)

theorem Harvest.Sound.newCharge (a : h.Sound sc u s w) :
    price h.board.signed h.board.T + price h.board.signed h.board.C =
      price h.board.p h.board.new := by
  rw [←(freshRows h.board).1,←(freshRows h.board).2]
  exact pricePairs _ _ _ _ (fun k m=>a.capital.df3 k (a.visitedFee m).1)

omit [LT P] [Std.LawfulOrderLT P] in
theorem Harvest.Sound.dummyFree (a : h.Sound sc u s w) :
    ParityRank.Free h.board.M (h.board.D++h.board.U) (h.board.E++h.board.W) :=
  (Escrow.relabel h.ledger a.phase.base.armed.ready.table h.walk).pivot

theorem Harvest.Sound.originalMatch (a : h.Sound sc u s w) :
    Match (h.ledger.reservedGraph h.front.desk)
      (fun i=>i∈h.board.X++h.board.Y) h.board.matching := by
  obtain ⟨m,hm,_⟩ := a.cards.justOne a.phase.base.escrow a.phase.base.armed.ready a.collision a.distinct
  have nd := a.exact.2.2.2.1
  exact ParityTight.promote a.annotation.d nd hm
    ((ParityAugment.identify a.annotation.plan.exactSupport).mpr
      (ParityNonzero.as_match nd a.annotation.only.1))

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
     [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem chargeWires (q : Nat→Lex P) (Q : Nat→Nat→Lex P) (g : Nat→Gate Nat)
    (fee : ∀ k∈L,Q (g k).row (g k).col=q k) :
    cost Q (wires (L.map g))=price q L := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    change Q (g i).row (g i).col + cost Q (wires (l.map g)) = q i + price q l
    rw [fee _ List.mem_cons_self,ih (fun _ m=>fee _ (List.mem_cons_of_mem _ m))]

theorem Harvest.Sound.pathCost (a : h.Sound sc u s w) :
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

theorem Harvest.Sound.realCost (a : h.Sound sc u s w) :
    price h.board.a (h.board.R++h.board.Z)=0 := by
  have v := a.pathCost
  rw [Proposal.X,Proposal.Y,price_append,price_append,price_append] at v
  rw [price_append]
  have z := a.oldCharge
  grind

#print axioms freshRows
#print axioms Harvest.Sound.visited
#print axioms Harvest.Sound.usedSlots
#print axioms Harvest.Sound.visitedFee
#print axioms pricePairs
#print axioms Harvest.Sound.oldCharge
#print axioms Harvest.Sound.newCharge
#print axioms Harvest.Sound.dummyFree
#print axioms Harvest.Sound.originalMatch
#print axioms chargeWires
#print axioms Harvest.Sound.pathCost
#print axioms Harvest.Sound.realCost
end PortChart.Exit
