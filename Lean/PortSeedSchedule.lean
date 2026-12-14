import PortSeedHot

/-! Every issued lane inherits its tree and exact price from the same initial
resident banks, independently of all earlier lane publications. -/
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
open PortScanSort (levels)
open PortLaneColdLaunch (Init)
open PortRecordRoute (inj)
variable {u : Ctrl F P} {k : Nat} {r : Way prior}

theorem highQ (prior : PortRosterBootPC.Ready t price D x) :
    x.index 2≤(zone prior).R := Nat.le_add_right _ _

theorem Padded.maxQueue (h : Padded prior y trees) :
    (queue prior).length≤2^(zone prior).depth ∧ 2^(zone prior).depth≤D.N := by
  constructor
  · rw [cardinal]
    exact h.board.capacity
  have b := (PortRecordScale.extent D.positive).2
  change 2^(PortRecordScale.log D.u.n+1)≤64*D.u.n
  rw [Nat.pow_succ]
  unfold PortRecordScale.width at b
  omega

theorem heightBound (prior : PortRosterBootPC.Ready t price D x) :
    FiveScanFast.height (lifted prior)≤levels D.N := by
  have lo := liftedSize prior
  exact Nat.succ_le_succ (FiveIndexCost.monotone (show (lifted prior).xs.length≤64*D.u.n by omega))

theorem Padded.cutFacts (h : Padded prior y trees) (r : Way prior) :
    Good (names prior r) (trimAt prior r (rootTree prior trees r)) ∧
    items (trimAt prior r (rootTree prior trees r)) ⊆ items (rootTree prior trees r) ∧
    depth (trimAt prior r (rootTree prior trees r))≤levels D.N := by
  obtain ⟨g,d,o⟩ := h.rawFacts r
  let s : FiveScanFast.Stock (lifted prior) := ⟨rootTree prior trees r,g,d⟩
  obtain ⟨g',eq,e⟩ := FiveScanFast.trimmed (lifted prior) (speaker prior r) (mode prior r) s o
  refine ⟨g',?_,Nat.le_trans e (heightBound _)⟩
  change items (FiveScanFast.cut _ (speaker prior r) (mode prior r) s) ⊆ items s.t
  rw [eq]
  exact fun _ t => (List.mem_filter.mp (List.mem_filter.mp t).1).1

theorem Hot.room (p : Init (2*D.N) prior y trees) (h : Hot prior trees y k z)
    (live : k<(queue prior).length) : z.index 60+8*levels D.N≤z.index 87 := by
  have a := p.1.maxQueue
  have c := p.2.2.1
  have low : y.index 60=clone prior := p.1.floor
  have b := Nat.mul_le_mul (show k+1≤2*D.N by omega)
    (show 8*levels D.N≤8*levels D.N+4*levels D.N by omega)
  rw [Nat.succ_mul] at b
  have g := h.bound
  rw [h.outer.stack]
  omega

theorem Hot.atPrice (p : Padded prior y trees) (h : Hot prior trees y k z)
    {i : Nat} (m : i∈(lifted prior).xs) :
    128≤i ∧ i+1<(zone prior).R ∧ z.index i=(lifted prior).g.block i+1 ∧
      PortIndexPacket.price z i=(lifted prior).g.h i := by
  obtain ⟨l,a,b,_,_,v⟩ := p.inverted m
  have low := highQ prior
  refine ⟨l,by omega,(h.outer.keep _ (by omega)).trans b,?_⟩
  rw [←v]
  unfold PortIndexPacket.price
  rw [h.outer.val _ (by omega) (by omega),h.outer.val _ (by omega) (by omega)]

theorem Hot.sameCosts (p : Padded prior y trees) (h : Hot prior trees y k z)
    (r : Way prior) :
    let e := firstAt prior r (rootTree prior trees r)
    e.1.map (fun i=>(feeAt prior z r i,laneAt prior r))=
      e.1.map (fun i=>(feeAt prior y r i,laneAt prior r)) := by
  intro e
  cases chosen : e.1 with
  | none => rfl
  | some i =>
    have c := p.cutFacts r
    have m := p.rootMem r i (c.2.1 (firstMem r c.1 chosen))
    obtain ⟨l,a,_⟩ := h.atPrice p m
    obtain ⟨o,b,_⟩ := h.atPrice p (senderMem prior r)
    have eq := PortLaneHot.nextPrice (x:=y) (y:=z) (bool:=mode prior r)
      (sender:=speaker prior r) (j:=i) ⟨by omega,b⟩ ⟨by omega,a⟩ h.outer.val
    simp only [Option.map_some,feeAt,eq]

theorem nextTail (trees : Trees) (n : ord r=k) :
    replaceAt (tailAt prior trees k) r (firstAt prior r (rootTree prior trees r)).2=
      tailAt prior trees (k+1) := by
  funext q
  by_cases a : q=r
  · subst q;simp [replaceAt,tailAt,n]
  have g : ord q ≠ k := fun e=> a (inj (e.trans n.symm))
  simp [replaceAt,tailAt,a,show ord q<k+1 ↔ ord q<k by omega]

theorem nextLead (trees : Trees) (n : ord r=k) :
    update (prior:=prior) r (firstAt prior r (rootTree prior trees r)).1
      (leadAt prior trees k)=leadAt prior trees (k+1) := by
  funext q
  by_cases a : q=r
  · subst q;simp [update,leadAt,n]
  have g : ord q ≠ k := fun e=> a (inj (e.trans n.symm))
  simp [update,leadAt,a,show ord q<k+1 ↔ ord q<k by omega]

#print axioms highQ
#print axioms Padded.maxQueue
#print axioms heightBound
#print axioms Padded.cutFacts
#print axioms Hot.room
#print axioms Hot.atPrice
#print axioms Hot.sameCosts
#print axioms nextTail
#print axioms nextLead

end PortSeedPair
