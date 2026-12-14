import PortAtlasSchedule

/-! Literal first publication on the lane addressed by the current counter.
No caller-supplied next edge and no preloaded packet head. -/
/-! A full literal row-initialization episode: strict price cut followed by the first ordered extraction and update. -/
namespace PortAtlas
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortSeedPair (recordEq)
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
open PortScanSort (levels)

open PortRecordRoute (inj)
open PortChart.Replay (many manyRun)
variable {u : Ctrl F P} {k : Nat} {r : Way prior}

def rowFee (prior : Request t price D x) :=
  155*levels D.N+28*(zone prior).depth+106

theorem Hot.one (p : Init (2*D.N) prior y trees) (h : Hot prior trees y k z)
    (live : k<(queue prior).length) (n : ord r=k) :
    let e := firstAt prior r (rootTree prior trees r)
    ∃ v b, Runs D.sc D.u rowCommand z v (rowFee prior) ∧
      b≤8*levels D.N ∧ Hold (zone prior).R (levels D.N) z v ∧
      Dock prior (z.index 60+b) (tailAt prior trees (k+1)) (leadAt prior trees (k+1)) v ∧
      (zone prior).heap.state v=(((zone prior).heap.state z).set r
        (e.1.map (fun i=>(feeAt prior y r i,laneAt prior r)))).1 := by
  intro e
  have raw : tailAt prior trees k r=rootTree prior trees r := by simp [tailAt,n]
  have sel : z.index 101=laneAt prior r := by rw [laneAt,recordEq,n];exact h.pointer
  obtain ⟨lo,hi,tag,priceAt⟩ := h.atPrice p.1.toPadded (senderMem prior r)
  have keys : ∀ i∈items (tailAt prior trees k r), 128≤i ∧ i+1<(zone prior).R ∧
      PortIndexPacket.price z i=(lifted prior).g.h i := by
    rw [raw]
    intro i m
    obtain ⟨g,a,_,j⟩ := h.atPrice p.1.toPadded (p.1.rootMem r i m)
    exact ⟨g,a,j⟩
  obtain ⟨g,a,o⟩ := p.1.rawFacts r
  obtain ⟨c,l,e⟩ := p.1.cutFacts r
  have run := h.dock.perform sel lo hi tag priceAt keys (by rw [raw];exact g)
    (by rw [raw];exact o) (by rw [raw];exact c) (by rw [raw];exact l)
    (H:=levels D.N) (by rw [raw];exact Nat.le_trans a (heightBound _))
    (by rw [raw];exact e) (h.room p live)
  rw [raw] at run
  obtain ⟨v,b,s,d,m,w,eq⟩ := run
  rw [nextTail trees n,nextLead trees n] at w
  rw [h.sameCosts p.1.toPadded r] at eq
  exact ⟨v,b,s,d,m,w,eq⟩

def publish := rowCommand ;;ₚ many 101 6

theorem Hot.publish (p : Init (2*D.N) prior y trees) (h : Hot prior trees y k z)
    (live : k<(queue prior).length) :
    ∃ w,Runs D.sc D.u PortAtlas.publish z w (rowFee prior+6) ∧
      Hot prior trees y (k+1) w := by
  let r : Way prior := PortRecordRoute.traceAt _ k
  have n : ord r=k := PortRecordRoute.index (Nat.lt_of_lt_of_le live p.1.maxQueue.1)
  obtain ⟨v,b,s,d,m,raw,eq⟩ := h.one p live n
  let w := setI v 101 (v.index 101+6)
  have f := bumpRegister v
  obtain ⟨dok,same⟩ := raw.register f
  have alloc : w.index 60=z.index 60+b := (f.keep _ (by decide)).trans raw.allocation
  have hi := headerLow prior
  refine ⟨w,s.seq (manyRun D.sc D.u v 101 6),?_,?_,
    (h.outer.hold p.2.2.2 m).register f,?_,?_,?_,?_⟩
  · rw [alloc];exact dok
  · rw [alloc,Nat.succ_mul];have := h.bound;omega
  · change v.index 101+6=_
    rw [m.keep _ (by omega),h.pointer];omega
  · change v.index 102=_
    exact (m.keep _ (by omega)).trans h.heap
  · change v.index 105=_
    exact (m.keep _ (by omega)).trans h.limit
  intro q
  unfold w
  rw [same,eq,PortDeadlineTree.Tree.set_at,←nextLead trees n]
  by_cases a : q=r
  · subst q;simp [update]
  simp [a,Ne.symm a,update,h.slots q]

#print axioms Hot.one
#print axioms Hot.publish

end PortAtlas

