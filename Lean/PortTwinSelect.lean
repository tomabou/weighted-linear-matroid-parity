import PortTwinHarvest
import PortChartContactPay
import PortForcedMatch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Each renewed positive cut has just one crossing edge of the old
matching. Hence the arbitrary degree-one peel order, rather than the
logical shelf order, recovers exactly ParitySelect.source. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

open StencilClipSpec (agrees)
open PortChart.Exit (Harvest)
open ForestLine.Executable (Proposal)
open StencilPivotQueue (Pairs)
variable {xs : Pairs}

structure Selected (p : Gate Nat) (i j : Nat) (xs : Pairs) : Prop where
  mem : (i,j)∈xs
  left : p.mark i=true
  right : p.mark j=false
  only : ∀ e∈xs,p.mark e.1=true → p.mark e.2=false → e=(i,j)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h : Harvest F P}

theorem selected (ok : h.Contact sc u) (mem : k∈h.board.new)
    (arr : xs.Perm (h.board.X.map (fun i=>(i,h.board.matching i)))) :
    let b := h.board
    let p := b.active k
    let i := (b.tags b.matching).src p.row
    Selected p i (b.matching i) xs := by
  let b := h.board
  let p := b.active k
  let i := (b.tags b.matching).src p.row
  let f := b.matching
  have ptr : p∈b.newGates := List.mem_map_of_mem mem
  have start : i∈b.X := ok.annotation.schedule.fromRow _ ptr
  have hit : p.mark i=true ∧ p.mark (f i)=false := ok.annotation.schedule.cross _ ptr
  have pos : (h.ledger.reservedGraph h.front.desk).pos (fun j=>inside p j=true) := by
    obtain ⟨e,r,_⟩ := ok.visitedFee mem
    exact ⟨k,e,r,by unfold p b;rw [marks ok k mem];rfl⟩
  have one := ok.originalMatch.tight _ pos
  have enter (d : Nat) (md : d∈b.X) (v : p.mark d=true) (z : p.mark (f d)=false) :
      let a := if p.tipRow then d else f d
      a∈b.X++b.Y ∧ inside p a=true ∧ ¬inside p (f a)=true := by
    obtain ⟨mate,inv,_⟩ := ok.annotation.only.1.row _ md
    change f (f d)=d at inv
    dsimp only
    cases e : p.tipRow
    · rw [if_neg Bool.false_ne_true,inv]
      exact ⟨List.mem_append_right _ mate,by simp [inside,flags,e,z],by simp [inside,flags,e,v]⟩
    rw [if_pos rfl]
    exact ⟨List.mem_append_left _ md,by simp [inside,flags,e,v],by simp [inside,flags,e,z]⟩
  refine ⟨arr.mem_iff.mpr (List.mem_map.mpr ⟨i,start,rfl⟩),hit.1,hit.2,?_⟩
  intro e me v z
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp (arr.mem_iff.mp me)
  have eq := one _ _ (enter d md v z) (enter i start hit.1 hit.2)
  have same : d=i := by
    cases e : p.tipRow
    · rw [e,if_neg Bool.false_ne_true,if_neg Bool.false_ne_true] at eq
      exact ((ok.annotation.only.1.row _ md).2.1).symm.trans
        ((congrArg f eq).trans (ok.annotation.only.1.row _ start).2.1)
    rw [e,if_pos rfl,if_pos rfl] at eq
    exact eq
  subst d
  rfl

def Chosen (a : Tags Nat) (m : Nat→Nat) (ps : List (Gate Nat)) (xs : Pairs) :=
  ∀p∈ps, Selected p (a.src p.row) (m (a.src p.row)) xs

theorem allSelected (ok : h.Contact sc u)
    (arr : xs.Perm (h.board.X.map (fun i=>(i,h.board.matching i)))) :
    Chosen (h.board.tags h.board.matching) h.board.matching h.board.newGates xs := by
  intro p mem
  change p∈h.board.new.map h.board.active at mem
  obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mem
  exact selected ok mk arr

theorem onOld (ok : h.Contact sc u)
    (e : agrees h.front.desk.shelf.M (eval s) h.front.desk.shelf.rows h.front.desk.shelf.cols) :
    ParityNonzero.Only (eval s) h.board.X h.board.Y h.board.matching := by
  apply ParityAugment.transfer _ ok.annotation.only
  intro i hi j hj
  apply e
  · apply (axes h).1.symm.subset
    rcases List.mem_append.mp hi with on|on
    · exact List.mem_append_left _ (ok.annotation.labels.labels.old.mem_iff.mpr (List.mem_append_right _ on))
    exact List.mem_append_right _ (List.mem_append_right _ on)
  apply (axes h).2.symm.subset
  rcases List.mem_append.mp hj with on|on
  · exact List.mem_append_left _ (ok.annotation.labels.labels.enter on)
  exact List.mem_append_right _ (List.mem_append_right _ on)

theorem solved (ok : h.Contact sc u)
    (e : agrees h.front.desk.shelf.M (eval s) h.front.desk.shelf.rows h.front.desk.shelf.cols) :
    ∃ xs probes, PortForcedMatch.solve (eval s) h.board.X h.board.Y=some (xs,probes) ∧
      Chosen (h.board.tags h.board.matching) h.board.matching h.board.newGates xs ∧
      xs.length=h.board.X.length ∧ probes≤3*h.board.X.length^2 := by
  obtain ⟨edges,k,r,perm,eff⟩ := PortForcedMatch.exact ok.exact.2.2.2.1 (onOld ok e)
  exact ⟨edges,k,r,allSelected ok perm,by simpa using perm.length_eq,eff⟩

#print axioms selected
#print axioms solved
end PortTwin

