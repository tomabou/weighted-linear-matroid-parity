import PortChartBoundaryDescend
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


open ParityShieldPort (depth)
open PortPivot
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (zero : Zero h.board v) (mk : k∈h.board.new)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs


include a mk
theorem droppedDown (mi : i∈((B).X++(B).C)++((B).Y++(B).T))
    (on : (B).zones k i=true)
    (hit : Touch ((B).installed (B).matching) (T₀) i)
    (out : i∉(B).rows++(B).cols) :
    ∃l∈(B).new,l≠k ∧ Below (W).sets l k ∧ i=bud (W) l := by
  have kc:=(a.visitedFee mk).1
  have d:=Docket.originalContact a
  obtain ⟨l,ml,mark⟩:=thrown a mi out
  have lc:=(a.visitedFee ml).1
  have sel:=(a.atDisk lc mark).mpr ml
  have inside : (W).sets k i=true :=
    ((W).oldZone (a:=h.front.desk) (a.onShelf sel) k).symm.trans on
  have edge : Touch h.front.desk.shelf.M (T₀) i := by
    change Touch ((B).M) (T₀) i
    unfold Touch at hit ⊢
    rw [fixedOriginal a.annotation (a.newTip mk) sel,fixedOriginal a.annotation sel (a.newTip mk)] at hit
    exact hit
  rcases Slice.marks.mp mark with isBud|isTip
  · have ne : l≠k := by
      intro eq
      subst l
      rw [isBud] at inside
      exact Bool.false_ne_true ((d.both lc).2.1.symm.trans inside)
    have same : (W).sets k (bud (W) l)=(W).sets k (tip (W) l) :=
      Classical.byContradiction (fun e=>ne (((d.door lc kc).mp e).symm))
    have yes : (W).sets k (bud (W) l)=true := by rw [isBud] at inside;exact inside
    exact ⟨_,ml,ne,d.below lc kc (same.symm.trans yes),isBud⟩
  subst i
  have ne : l≠k := by
    intro eq
    subst l
    have z : h.front.desk.shelf.M (tip (W) k) (tip (W) k)≠0:=edge.elim id id
    have ⟨row,col⟩:=a.phase.base.armed.ready.live.sparse.2 _ _ z
    exact Shelf.noCross a.phase.base.armed.ready.live.sparse row col
  have sub:=d.below lc kc inside
  have away : (W).sets l (T₀)=false := by
    have same : (W).sets l (D₀)=(W).sets l (T₀) :=
      Classical.byContradiction (fun e=>ne ((d.door kc lc).mp e))
    exact Bool.eq_false_iff.mpr (fun e=>Bool.false_ne_true
      ((d.both kc).2.1.symm.trans (sub _ (same.trans e))))
  have end₀:=Slice.gateOnly a.phase.base ⟨a.cards.shape,a.cards.secure⟩ lc away edge.symm
  have old : Slice.Mark (W) l (T₀) := by rw [end₀];exact Slice.outer
  exact (ne (Slice.oneMark a.phase.base lc kc old Slice.innerTip)).elim

omit mk a in
theorem branchSub (_ml : l∈(B).new) (sub : Below (W).sets l k) :
    Below (B).zones l k := fun _ m=>sub _ m

theorem otherBud (ml : l∈(B).new) (ne : l≠k) (sub : Below (W).sets l k) :
    (B).zones k (bud (reserve (B)) l)=true := by
  have lc:=(a.visitedFee ml).1
  have kc:=(a.visitedFee mk).1
  have d:=Docket.originalContact a
  have on : (W).sets k (bud (W) l)=true := by
    have eq : (W).sets k (bud (W) l)=(W).sets k (tip (W) l) :=
      Classical.byContradiction (fun e=>ne (((d.door lc kc).mp e).symm))
    exact eq.trans (sub _ (d.both lc).1)
  change (W).sets k ((W).copied h.front.desk.vacant (bud (reserve (B)) l))=true
  rw [copyBudContact a lc]
  exact on

#print axioms droppedDown
#print axioms branchSub
#print axioms otherBud
end PortChart.Exit.Boundary
