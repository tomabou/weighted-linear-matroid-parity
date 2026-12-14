import PortChartSignedVault
import BoardChronicleReshape
import PortOwnerAwake
namespace PortOwnerView
theorem AwakeView.awakeEntry {F P : Type} {a b : ForestLine.Executable.Desk F P}
    {i : Nat} {t r : Nat→Option Nat} (v : AwakeView a b t r)
    (mi : i∈a.shelf.axes) (pos : a.s.g.role i = .plus) : b.s.entry i=a.s.entry i := v.gate i mi pos
#print axioms AwakeView.awakeEntry

end PortOwnerView
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
open PortArm (owner slot pointer Directory)
open PortArm.Donor (Tagged)
open PortRoster (Roster Encoded Shows Slot)
open PortRoster.Stem (encode)
open PortChart.Exit (Station Books)
open PortScanArena (mark Arena)
open PortChart.Exit.Sweeper (scheduling stageEq deckSize axisCol)
open PortChart.Replay (hop jumped hopRun Untouched)
variable {r : Roster} {h₀ : Books P} {L : Nat}
open PortOwnerView (AwakeView reshape)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {g : Frontline F P}

theorem awakeSideEq (h : AwakeView f.desk g.desk f.mark g.mark) (i : Nat) :
    side g i=side f i := by rw [side,side,h.roles,h.side]

theorem sameAwakeStage (a : Station sc u f h₀) (v : AwakeView f.desk g.desk f.mark g.mark) (i : Nat) :
    stage g i=stage f i := by
  by_cases pos : f.desk.s.g.role i=.plus
  · have mi:=a.armed.ready.live.live pos
    rw [stage,stage,v.roles,v.prev i mi pos,v.tags i mi,v.side,v.awakeEntry mi pos]
  unfold stage
  rw [v.roles]
  cases g.desk.s.prev (g.desk.s.g.block i) <;>
    cases f.desk.s.prev (f.desk.s.g.block i) <;>simp [pos]

theorem Marks.readAwakeView (h : Marks N T A N x y) (lo : 64≤T)
    (ready : Station sc u f h₀)
    (v : AwakeView f.desk g.desk f.mark g.mark)
    (dir : Directory T N x g.desk.s) (sign : Tagged T N x g.mark)
    (showing : Shows N r false g.desk.shelf.rows g.desk.shelf.cols)
    (img : ∀ i,i<N→x.index (A+i)=(r i).code)
    (words : ∀ i,i∈g.desk.shelf.axes→x.index (roles T N+i)=PortClockShift.code (g.desk.s.g.role i)) :
    Map N T (workBase T N) y g := by
  obtain ⟨nodes,links⟩ := h.directory lo dir
  refine ⟨dir.slots.bounded,nodes,links,fun i hi=>(h.sign i hi).trans (sign i hi),
    h.addr,h.name,?_⟩
  intro i hi
  rw [h.tint i hi,img i hi,awakeSideEq v]
  rw [v.shelf] at showing
  rw [v.shelf,v.roles] at words
  exact rawColor ready showing i hi _ (words i)

theorem Opened.evaluatedAwakeView (h : Opened x y) (a : Station sc u f h₀) (w : Within N f)
    (view : AwakeView f.desk g.desk f.mark g.mark)
    (m : Map N T M x g) (lo : 64≤T) (high : 64≤M)
    (slotAt : x.index 18=slot T i) (addr : x.index 17=cell M i) (bound : i<N) :
    edge (y.index 23) (y.index 19) (y.index 14) (y.index 20) (y.index 25) (y.index 27)=address g M i := by
  have gate := h.gateEq m slotAt bound
  have pr := h.prev
  rw [slotAt,m.slotAt i bound,m.ownerAt.prev _ (m.bounded i bound)] at pr
  rw [h.tone,addr,m.tone i bound,pr,h.tag,slotAt,m.slotAt i bound,m.signedAt _ (m.bounded i bound),gate,
    awakeSideEq view,address,sameAwakeStage a view]
  have v:=a.armed.ready.live
  by_cases pos : f.desk.s.g.role i=.plus
  · have active:=v.live pos
    rw [view.prev i active pos,view.tags i active,view.awakeEntry active pos]
    refine rawEdge a (by omega) ?_
    intro j live prev
    have jb := w _ (v.live (v.book.parent _ _ live prev).1)
    rw [view.prev i active pos,prev,pointer] at pr
    have t := h.arc (by rw [pr];unfold slot;omega)
    rw [pr,m.loc j jb] at t
    exact ⟨t,by rw [h.tint (by rw [t];unfold cell;omega),t,m.tone j jb,awakeSideEq view]⟩
  simp only [edge,side,ite_eq_right pos,ite_true,stage]
  cases f.desk.s.prev (f.desk.s.g.block i) <;>simp [pos]

#print axioms awakeSideEq
#print axioms sameAwakeStage
#print axioms Marks.readAwakeView
#print axioms Opened.evaluatedAwakeView

end PortScrub
