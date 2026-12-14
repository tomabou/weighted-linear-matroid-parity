import PortSeedBody
import PortScanBank

/-! Physical lane entries are the exact fee-and-oriented-address image of
the reference streams. Receiver position equality is checked against the
actual row/column classes rather than assumed by the caller. -/
/-! A full literal row-initialization episode: strict price cut followed by the first ordered extraction and update. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortScanRecovered (Ready)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 1400000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : PortRosterBootPC.Ready t price D x}

open PortRecordBank (chosen labels ofLabels)
open PortLaunch.Records (ptr)
open PortRecordRoute (ord)
open FiveScanIndex (Tree items)
open FiveScanFast (axis)
set_option linter.unusedSectionVars false
open PortDeadlineHeap (spine head)
open PortLaneDirectory (Directory)
open PortLaneHeaders (Headers)
open PortLaneLayout (Geometry)
open FiveScanIndex (Good depth)
open PortLaneDirectory (replaceAt)
open PortLaneLayout (record)
open PortSeedThreshold (Edited source root clipped)
open PortIndexPacket (price deadline)
open ParityPrice (Lex)
open FiveScanIndex (extract)
open PortLaneAdvance (Done)
open PortScanLift (raw)
open FiveScanIndex (remaining)
variable {u : Ctrl F P} {k : Nat} {r : Way prior}

def project (a : FiveScan.Task Nat Nat (Lex P) F) (e : Nat×Nat) :=
  (FiveScan.due a e, if a.g.pos e.1 then e else (e.2,e.1))

def reference (a : FiveScan.Task Nat Nat (Lex P) F) (c : Pick) :=
  (FiveScan.stream a (c.label,FiveScan.group a c.direct)).map (project a)

def monetary (prior : PortRosterBootPC.Ready t price D x) (trees : Trees) (y : Ctrl F P)
    (r : Way prior) :=
  PortLaneSeries.model (feeAt prior y r) (edgeAt prior y r) (published prior trees r)
    (names prior r) (forbidden prior r) (restTree prior trees r)

theorem Padded.coin (h : Padded prior y trees) (m : ord r<(queue prior).length)
    {i : Nat} (hit : i∈elements prior trees r) :
    (feeAt prior y r i, edgeAt prior y r i)=
      project prior.toSorted.sample.shot.task ((pick prior r).label,raw (PortLaunch.Records.base t D) i) := by
  obtain ⟨sm,plus,loc⟩ := senderOn m
  obtain ⟨_,_,_,o,_,priceAt⟩ := h.inverted sm
  obtain ⟨_,_,_,j,_,q⟩ := h.inverted (h.belongs r hit)
  have inList : i∈items (rootTree prior trees r) := (h.cutFacts r).2.1 (List.mem_filter.mp hit).1
  rw [h.bankList m] at inList
  have flag : FiveScan.high (lifted prior) i=(pick prior r).direct :=
    beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp inList).1).2
  have eq : FiveScan.due (lifted prior) (speaker prior r,i)=
      FiveScan.due prior.toSorted.sample.shot.task ((pick prior r).label,raw (PortLaunch.Records.base t D) i) := by
    simp [FiveScan.due,ParityGuard.deadline,speaker,lifted,PortScanLift.task]
  have location : prior.toSorted.sample.shot.task.g.pos (pick prior r).label=(pick prior r).row := by
    simpa [speaker,lifted,PortScanLift.task] using! loc
  have label : y.index (speaker prior r+1)=(pick prior r).label :=
    o.trans (PortScanLift.name _ _)
  unfold project
  refine Prod.ext ?_ ?_
  · change feeAt prior y r i=_
    rw [←eq,feeAt,deadline,priceAt,q,mode,←flag]
    simp [FiveScan.due,ParityGuard.deadline,FiveScan.high,plus]
  change edgeAt prior y r i=_
  simp only [edgeAt,side,label,j,location]

theorem Padded.streamAt (h : Padded prior y trees) (m : ord r<(queue prior).length) :
    (elements prior trees r).map (fun i => ((pick prior r).label,raw (PortLaunch.Records.base t D) i))=
      FiveScan.stream prior.toSorted.sample.shot.task
        ((pick prior r).label,FiveScan.group prior.toSorted.sample.shot.task (pick prior r).direct) := by
  obtain ⟨g,d,_⟩ := h.rawFacts r
  let s : FiveScanFast.Stock (lifted prior) := ⟨rootTree prior trees r,g,d⟩
  have u := PortScanBank.exactSeries (b:=s) (r:=(pick prior r).direct)
    (speaker prior r) (h.bankList m)
  have eq : (elements prior trees r).map (speaker prior r,·)=
      FiveScan.stream (lifted prior) (speaker prior r,FiveScan.group (lifted prior) (pick prior r).direct) := by
    rw [←u,FiveScanFast.start,ite_eq_left (senderOn m).2.1]
    rfl
  let key : Nat×Nat → Nat×Nat := fun e => (raw (PortLaunch.Records.base t D) e.1,raw (PortLaunch.Records.base t D) e.2)
  have k := congrArg (List.map key) eq
  rw [lifted,PortScanLift.group] at k
  have w := PortScanLift.stream (PortLaunch.Records.base t D) prior.toSorted.sample.shot.task
    ((pick prior r).label,FiveScan.group prior.toSorted.sample.shot.task (pick prior r).direct)
  change FiveScan.stream _ (speaker prior r,_) = _ at w
  rw [w] at k
  simpa [key,Function.comp_def,List.map_map,speaker,PortScanLift.edge] using! k

theorem Padded.moneyAt (h : Padded prior y trees) (m : ord r<(queue prior).length) :
    monetary prior trees y r=reference prior.toSorted.sample.shot.task (pick prior r) := by
  unfold monetary PortLaneSeries.model
  change (PortLaneLiveRows.contents (published prior trees) (names prior) (forbidden prior)
    (restTree prior trees) r).map _=_
  rw [h.exactBody,reference,←h.streamAt m,List.map_map]
  exact List.map_congr_left fun _ member => h.coin m member

theorem zeroRow (trees : Trees) (y : Ctrl F P) (m : ¬ord r<(queue prior).length) :
    monetary prior trees y r=[] := by
  unfold monetary
  rw [publishedEq,restEq,rootTree,ite_eq_right m]
  rfl

#print axioms Padded.coin
#print axioms Padded.streamAt
#print axioms Padded.moneyAt
#print axioms zeroRow

end PortSeedPair
