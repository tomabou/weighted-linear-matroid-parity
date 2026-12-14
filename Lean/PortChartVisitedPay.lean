import PortChartVisitedSlots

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

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
     [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem reverseSigned {p q : Nat→Lex P} (h : ∀ i∈L,p i = -q i) :
    price p L = -price q L := by
  induction L with
  | nil => change (0:Lex P) = -0;grind
  | cons i l ih =>
    have u := h i List.mem_cons_self
    have v := ih (fun _ m=>h _ (List.mem_cons_of_mem _ m))
    change p i+price p l = -(q i+price q l)
    grind

theorem Harvest.Sound.flipped (a : h.Sound sc u s w) (mi : i∈h.board.R++h.board.Z) :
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

theorem Harvest.Sound.finalSlots (a : h.Sound sc u s w) :
    (h.board.old++h.board.new).map (fun k=>(h.board.active k).row) = h.board.dummyRows ∧
    (h.board.old++h.board.new).map (fun k=>(h.board.active k).col) = h.board.dummyCols := by
  let b := h.board
  have left : b.gates.map Gate.row = b.dummyRows := by
    rw [Proposal.gates,List.map_append];exact congrArg (fun xs=>xs++b.T) a.annotation.labels.rows
  have right : b.gates.map Gate.col = b.dummyCols := by
    rw [Proposal.gates,List.map_append];exact congrArg (fun xs=>xs++b.C) a.annotation.labels.cols
  rw [a.annotation.gates,List.map_map] at left right
  exact ⟨left,right⟩

theorem Harvest.Sound.visitedPay (a : h.Sound sc u s w) :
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

theorem parityPairs (p : Nat→Bool) (x y : Nat→Nat) (nd : L.Nodup)
    (h : ∀ i∈L,p (x i)≠p (y i) ↔ k=i) :
    (pop p (L.map x)+pop p (L.map y))%2 = if k∈L then 1 else 0 := by
  induction L with
  | nil => simp [pop]
  | cons i l ih =>
    have z := h i List.mem_cons_self
    have v := ih (List.nodup_cons.mp nd).2 (fun _ m=>h _ (List.mem_cons_of_mem _ m))
    simp only [List.mem_cons,List.map_cons,pop]
    by_cases e : k=i
    · subst k
      rw [ite_eq_left (Or.inl rfl)]
      rw [ite_eq_right (List.nodup_cons.mp nd).1] at v
      have one : (p (x i)).toNat+(p (y i)).toNat=1 := by
        cases r : p (x i) <;> cases c : p (y i) <;> simp_all only [ne_eq,not_true_eq_false,
          Bool.false_eq_true,Bool.toNat_true,Bool.toNat_false] <;> grind
      omega
    · have zero : p (x i)=p (y i) := Classical.byContradiction (fun n=>e (z.mp n))
      simp only [zero,or_iff_right e]
      omega

theorem Harvest.Sound.realEven (a : h.Sound sc u s w) (mk : k∈h.board.cs) :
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

theorem Harvest.Sound.visitedOdd (a : h.Sound sc u s w) (mk : k∈h.board.cs) :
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

#print axioms reverseSigned
#print axioms Harvest.Sound.flipped
#print axioms Harvest.Sound.finalSlots
#print axioms Harvest.Sound.visitedPay
#print axioms parityPairs
#print axioms Harvest.Sound.realEven
#print axioms Harvest.Sound.visitedOdd
end PortChart.Exit
