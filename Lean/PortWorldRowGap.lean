import PortWorldRow
import PortSeedCommitGap
import PortWorldPumpGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortWorld
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)

open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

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
variable {m a : Nat} {r : Way prior} {bank : Way prior → Tree Nat Nat}
    {old : Way prior → Option Nat} {l : Nat} {u : Ctrl F P} {tree : Tree Nat Nat}

theorem Dock.performGap (h : Dock prior m bank old y)
    (slot : y.index 101=laneAt prior r)
    (real : 128≤speaker prior r) (before : speaker prior r+1<(zone prior).R)
    (tag : y.index (speaker prior r)=forbidden prior r+1)
    (priceAt : PortIndexPacket.price y (speaker prior r)=(lifted prior).g.h (speaker prior r))
    (keys : ∀ i∈items (bank r), 128≤i ∧ i+1<(zone prior).R ∧
      PortIndexPacket.price y i=(lifted prior).g.h i)
    (raw : Good (names prior r) (bank r))
    (sorted : (items (bank r)).Pairwise (fun i j => (lifted prior).g.h i≤(lifted prior).g.h j))
    (ok : Good (names prior r) (trimAt prior r (bank r)))
    (sub : items (trimAt prior r (bank r)) ⊆ items (bank r))
    {H : Nat} (bound : depth (bank r)≤H) (a : depth (trimAt prior r (bank r))≤H)
    (room : m+8*H≤y.index 87) :
    let e := firstAt prior r (bank r)
    ∃ z b, Runs D.sc D.u rowCommand y z (155*H+28*(zone prior).depth+106) ∧
      b≤8*H ∧ Hold (zone prior).R H y z ∧
      Dock prior (m+b) (replaceAt bank r e.2) (update (prior:=prior) r e.1 old) z ∧
      (zone prior).heap.state z=(((zone prior).heap.state y).set r
        (e.1.map (fun i=>(feeAt prior y r i,laneAt prior r)))).1 ∧
      Interior (m+8*H) y z := by
  intro e
  have selected : source y=speaker prior r := by rw [source,slot];exact h.headers.source r
  have pos := h.lane r
  have span := cloneBound r
  have held : PortIndexFootprint.Safe (frame prior) m (lifted prior).g.block y.index
      (bank r) (PortSeedThreshold.root y) := by
    rw [PortSeedThreshold.root,slot];exact h.dir.cursor r
  have good (i) (g : frame prior i) : 128≤i ∧ i≠y.index 101+4 := by
    rw [slot];exact ⟨g.1,((h.dir.clean i g).2 r).2⟩
  have fresh (i) (lo : m≤i) (_ : i<m+4*depth (bank r)) : frame prior i :=
    ⟨by omega,.inr (Nat.le_trans h.progress lo)⟩
  obtain ⟨v,j,k,l,next,edit,safe,gap⟩ :=
    PortSeedThreshold.runGap (sc:=D.sc) (u:=D.u) (lifted prior) (mode prior r)
      (speaker prior r) (by omega) selected real tag (by have := h.lane r;omega) (by omega) h.allocation
      (by omega) held good fresh rfl priceAt (fun i g=>⟨(keys i g).1,(keys i g).2.2⟩)
      sorted raw
  have stay := h.afterEdit slot edit bound (by omega)
  obtain ⟨freshTable,same⟩ := h.hotClip slot edit next safe
  have pointer : v.index (speaker prior r)=forbidden prior r+1 :=
    (stay.keep _ (by omega)).trans tag
  have turn : v.index 101=laneAt prior r := edit.step.trans slot
  have unpack :
      replaceAt bank r (trimAt prior r (bank r)) r=trimAt prior r (bank r) := by simp [replaceAt]
  unfold trimAt at unpack
  have sourceEq := edit.speaker.trans selected
  obtain ⟨z,i,cost,b,w,d,p,gap₂⟩ := freshTable.pumpGap turn sourceEq real pointer
    (by rw [unpack];exact ok) (H:=H) (by rw [unpack];exact a)
    (by rw [stay.stack];omega)
  rw [unpack,placedTwice (prior:=prior),Nat.add_assoc] at d
  rw [unpack,same] at p
  refine ⟨z,j+i,(k.seq cost).mono (by omega),by omega,stay.trans w,d,?_,?_⟩
  case refine_2 =>
    intro i lo hi
    obtain ⟨aa,bb⟩ := gap i (by omega) hi
    obtain ⟨cc,dd⟩ := gap₂ i (by omega) (by rw [stay.stack];exact hi)
    exact ⟨cc.trans aa,dd.trans bb⟩
  have eq : e.1.map (fun i=>(deadline v (speaker prior r) i (mode prior r),laneAt prior r))=
      e.1.map (fun i=>(feeAt prior y r i,laneAt prior r)) := by
    cases pick : e.1 with
    | none => rfl
    | some j =>
      have mem := firstMem r ok pick
      have hit := keys j (sub mem)
      have e := PortLaneHot.nextPrice (x:=y) (y:=v) (bool:=mode prior r)
        (sender:=speaker prior r) (j:=j) ⟨by omega,before⟩ ⟨by omega,hit.2.1⟩ stay.val
      simp only [Option.map_some,feeAt,e]
  rw [←eq]
  exact p


#print axioms Dock.performGap

end PortWorld
