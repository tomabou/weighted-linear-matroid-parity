import PortAwakeProjectionEncode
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

variable {o : Frontline F P}
structure SortedAwakeView (N T : Nat) (y : Ctrl F P) (f o : Frontline F P) (ds : List Cue) : Prop where
  perm : ds.Perm (deck f (order f))
  proper : ds.Pairwise (fun a b=>b.target≠a.stem)
  first : y.index 25=post (workBase T N) N
  last : y.index 26=post (workBase T N) N+4*ds.length
  stream : words (tape y) (post (workBase T N) N) ds
  dir : Directory T N y o.desk.s

theorem prepareAwakeView (a : Station sc u f h₀) (w : Within N f)
    (s : Start N T A x) (rg : Range N T A) (lo : 128≤T)
    (view : AwakeView f.desk o.desk f.mark o.mark)
    (dir : Directory T N x o.desk.s) (sign : Tagged T N x o.mark)
    (showing : Shows N r false o.desk.shelf.rows o.desk.shelf.cols)
    (img : ∀ i,i<N→x.index (A+i)=(r i).code)
    (refs : ∀ i,i∈o.desk.shelf.axes→x.index (roles T N+i)=PortClockShift.code (o.desk.s.g.role i)) :
    ∃ y ds,Runs sc u prepare x y (137*N+27) ∧ Surround N T x y ∧ SortedAwakeView N T y f o ds := by
  obtain ⟨b,bb,k⟩ := paintRun sc u rg s
  have m := k.readAwakeView (by omega) a view dir sign showing img refs
  have n := (k.frame.keep 1 (by decide) (by omega)).trans s.size
  obtain ⟨c,cc,d⟩ := encodeAwakeView a w view m (by omega) n k.root k.origin
  obtain ⟨e,ee,j⟩ := restoreRun sc u d (by omega)
  have g := inputDAG a w
  have sh : Sheet N (workBase T N) e (deck f (order f)) := by
    refine (d.sheetAwakeView view a w).copy (fun _ h=>(g.legal _ h).2.2) ?_
    intro i l _
    unfold workBase at l
    exact j.keep i (by omega) (fun _ h=>by unfold slot;omega)
  obtain ⟨y,ds,run,keep,perm,pr,ft,lt,wd⟩ := sortRun sc u g sh
    (by unfold workBase;omega) j.size j.work j.start j.output
  refine ⟨y,ds,(((bb.seq cc).seq ee).seq run).mono (by omega),
    ((k.frame.trans d.frame).trans j.frame).trans keep.frame,perm,pr,ft,lt,wd,?_⟩
  apply (j.directory d.map (by omega)).copy
  intro i l t
  unfold PortArm.limit at t
  exact keep.keep i (by omega) (by unfold workBase;omega)

open StencilStartup (directory)
theorem SortedAwakeView.input (h : SortedAwakeView (physical u.n) (mark u.n R) x f o ds)
    (ar : Arena t u R x) :
    PortChart.Exit.Sweeper.Driver.Input (directory t u.n) (tape x) ds := by
  have below := PortScanArena.below t u
  have above := ar.above
  refine ⟨?_,?_,?_⟩
  · change _≤x.index 25
    rw [h.first];unfold post workBase mark;omega
  · change x.index 26=x.index 25+_
    rw [h.first,h.last]
  change PortChart.Exit.Sweeper.Driver.words (tape x) (x.index 25) ds
  rw [h.first];exact h.stream



#print axioms prepareAwakeView
#print axioms SortedAwakeView.input

end PortScrub
