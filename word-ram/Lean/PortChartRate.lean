import PortChartAnnotation

namespace PortChart.Exit
open Lean.Grind ParityBR ParityRank ParityBridge ParityBud ForestLine.Executable ForestSquare
  ParityPeelMixed ParityNonzero ParityInstall ParityConnectSlots ParityPeelPass ParityInsertAug ParityProjection ParityConnectGate
variable {F Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  {b : Proposal F Q} {G : Graph Nat} {m : Nat→Nat} {r i j k : Nat}
  {A I K : Nat→Nat→F} {rs : List Nat}

variable (h : Annotated b G) {q : Nat→Q}

include h

theorem Annotated.scan : Scan b.zones b.p b.cs b.gate b.X b.Y b.old b.new := by
  rw [←h.S,←h.q,←h.cs];exact h.labels.cuts

theorem Annotated.gates : b.gates=(b.old++b.new).map b.active := by
  rw [Proposal.gates,List.map_append]
  exact congrArg (fun t=>t++b.newGates) (List.map_congr_left
    (fun _ m=>(retained h.scan m).symm))

theorem Annotated.indexed (m : k∈b.cs) :
    b.active k∈b.gates ∧ ParityConnectGate.Ports b.zones b.cs b.active k := by
  have use := h.all.mem_iff.mpr m
  rw [h.gates]
  exact ⟨List.mem_map_of_mem use,carried (h.scan.ports k use)⟩

theorem Annotated.place {p : Gate Nat} (m : p∈b.gates) : p.row∈b.rows ∧ p.col∈b.cols := by
  rcases List.mem_append.mp m with old|new
  · obtain ⟨r,c⟩ := h.plan.data.old p old
    exact ⟨List.mem_append_right _ (List.mem_append_left _ r),
      List.mem_append_right _ (List.mem_append_left _ c)⟩
  obtain ⟨r,c⟩ := h.plan.data.new p new
  exact ⟨List.mem_append_right _ (List.mem_append_right _ r),
    List.mem_append_right _ (List.mem_append_right _ c)⟩

theorem Annotated.fee (m : k∈b.cs) :
    b.amount (b.active k).row (b.active k).col=b.p k :=
  (ParityClose.charge _ _ _ _ _ _ h.ids (fun _ e=>splitKey (h.indexed m).2 e)).1 m

theorem Annotated.signed (q : Nat→Q) (mi : i∈b.rows) (mj : j∈b.cols) :
    b.prices q i + b.prices q j =
      -ParityPivotDual.col b.src q i + ParityPivotDual.col b.src q j := by
  have ne : j∉b.rows := fun m=>h.plan.post _ mj (List.mem_append_left _ m)
  rw [Proposal.prices,ParityDecode.signed,ite_eq_left mi,ParityDecode.signed,ite_eq_right ne]

def Annotated.up (h : Annotated b G) (m : Nat→Nat) (q : Nat→Q) :=
  ParityAugPrice.Updated h.d b.B b.N b.D b.E b.U b.W b.oldGates b.newGates (b.tags m) m q

theorem Annotated.copyRule (o : Only b.M b.X b.Y m) (up : h.up m q)
    (p : Gate Nat) (hp : p∈b.newGates) :
    q p.row = b.amount ((b.tags b.matching).src p.row) p.row -
      b.a ((b.tags b.matching).src p.row) ∧
    q p.col = b.amount p.col (b.matching ((b.tags b.matching).src p.row)) -
      b.a (b.matching ((b.tags b.matching).src p.row)) := by
  let r := (b.tags b.matching).src p.row
  have mem : r ∈ b.X := h.schedule.fromRow _ hp
  have eq := h.same o
  have act := up.2.1 p hp
  rw [h.S,h.cs,h.q,←b.sameTags eq,ParityGateH.Rule,←eq _ mem] at act
  have y : b.matching r ∈ b.Y := (h.only.1.row _ mem).1
  have ph := ParityAugPrice.on_path h.d h.plan
  have left : q r = b.a r := (up.1 _ (List.mem_append_left _ (ph.1 mem))).trans (congrFun h.price _)
  have right : q (b.matching r) = b.a (b.matching r) :=
    (up.1 _ (List.mem_append_right _ (ph.2 y))).trans (congrFun h.price _)
  change q p.row = b.amount r p.row - q r ∧
      q p.col = b.amount p.col (b.matching r) - q (b.matching r) at act
  rw [left,right] at act
  exact act

theorem Annotated.copy (o : Only b.M b.X b.Y m) (up : h.up m q)
    (i : Nat) (hi : b.present i) : b.copied i = q i := by
  simp only [Proposal.copied,tabEq]
  cases e : b.newGates.find? (fun p => p.row == i || p.col == i) with
  | none =>
    have old : i ∈ b.beforeRows ++ b.beforeCols := hi.resolve_right (by
      rintro ⟨p,m,a⟩
      have f := List.find?_eq_none.mp e p m
      rcases a with a|a <;> simp [a] at f)
    exact ((up.1 _ old).trans (congrFun h.price _)).symm
  | some p =>
    have hit := List.find?_some e
    have price := h.copyRule o up p (List.mem_of_find?_eq_some e)
    have test : p.row = i ∨ p.col = i := by simpa using hit
    by_cases r : p.row=i
    · subst i; simp only [↓reduceIte]; exact price.1.symm
    have c := test.resolve_left r
    subst i
    simp only [ite_eq_right r]
    exact price.2.symm

theorem Annotated.readPrice (o : Only b.M b.X b.Y m) (up : h.up m q)
    (i : Nat) (hi : i∈b.rows++b.cols) : b.signed i=b.prices q i := by
  simp only [Proposal.signed,Proposal.prices,ParityDecode.signed,ParityPivotDual.col,
    h.copy o up _ (h.cards i hi)]

#print axioms Annotated.scan
#print axioms Annotated.gates
#print axioms Annotated.indexed
#print axioms Annotated.place
#print axioms Annotated.fee
#print axioms Annotated.signed
#print axioms Annotated.copyRule
#print axioms Annotated.copy
#print axioms Annotated.readPrice
end PortChart.Exit
