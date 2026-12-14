import PortSignInterpret
/-! Both orientations of every newly copied gate satisfy the same physical
formula, including all price contributions from the other gates. -/
namespace PortSignInstall
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortGauge.Deck (value)
open PortGauge.Cache (raw)
open PortChart.Replay (Untouched hop hopRun jumped)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {g : Nat→Nat} {s : Nat→Bool} {f : Nat→Lex P} {ks ys xs : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {w : Lex P}
open ParityPeelPass (Gate)
open ParityInstall (Tags)
variable {a : Tags Nat} {m₀ : Nat→Nat} {e : Gate Nat} {es : List (Gate Nat)}
open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest reserve rack rackRows rackCols rackAxes)
open PortChart.Exit.Reopen.Gauge (feesContact)
open ParityBud (sep)
open ParityPivotDual (col)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h : Harvest F P} {b : Proposal F (Lex P)}

theorem newFees (ok : h.Contact sc u) (m : e∈h.board.newGates) :
    let b := h.board
    let x := (b.tags b.matching).src e.row
    b.signed e.row=b.a x-b.amount e.row x ∧
    b.signed e.col=b.a (b.matching x)-b.amount e.col (b.matching x) := by
  change e∈h.board.new.map h.board.active at m
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp m
  exact feesContact ok mk

theorem freshPrice (ok : h.Contact sc u) (pre : Pre h.board f)
    (m : e∈h.board.newGates) :
    formula h.board f e.row=h.board.signed e.row ∧
    formula h.board f e.col=h.board.signed e.col := by
  let b := h.board
  let a := (b.tags b.matching).src e.row
  obtain ⟨l,r⟩ := PortTwin.sources ok e m
  obtain ⟨rows,cols⟩ := ok.annotation.place (p:=e) (List.mem_append_right _ m)
  have nc : e.col∉b.rows := fun p=>ok.annotation.plan.post _ cols (List.mem_append_left _ p)
  have old : b.matching a∉b.beforeRows :=
    fun p=>ok.annotation.plan.labels.sep _ r (List.mem_append_left _ p)
  have w : sourceMap b e.row=a ∧ sourceMap b e.col=b.matching a :=
    wireHit _ _ _ (separate ok) m
  have first : f a= -b.a a := by
    rw [pre _ (List.mem_append_left _ l),col,ite_eq_left l]
  have last : f (b.matching a)=b.a (b.matching a) := by
    rw [pre _ (List.mem_append_right _ r),col,ite_eq_right old]
  have v : b.signed e.row=b.a a-b.amount e.row a ∧
      b.signed e.col=b.a (b.matching a)-b.amount e.col (b.matching a) := newFees ok m
  change e.row∈b.rows at rows
  change formula b f e.row=b.signed e.row ∧ formula b f e.col=b.signed e.col
  rw [formulaEq _ _ _ ok.annotation.all,formulaEq _ _ _ ok.annotation.all,col,col,
    ite_eq_left rows,ite_eq_right nc,w.1,w.2,first,last,v.1,v.2]
  grind only

theorem interprets (ok : h.Contact sc u) (pre : Pre h.board f)
    (m : i∈(rack h.board).axes) :
    formula h.board f i=(reserve h.board).p i := by
  change formula h.board f i=h.board.signed i
  rcases ok.annotation.cards i ((rackAxes h.board).subset m) with old|⟨p,v,rfl|rfl⟩
  · exact oldPrice ok pre old
  · exact (freshPrice ok pre v).1
  exact (freshPrice ok pre v).2

#print axioms newFees
#print axioms freshPrice
#print axioms interprets

end PortSignInstall
