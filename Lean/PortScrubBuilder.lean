import PortScrubRestore

/-! Four linear-time RAM phases, ending in an actual resident Driver
stream. There is no permutation oracle; the output is proved to be a
legal linear extension of the original sweep. -/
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

def prepare := ((paint ;;ₚ encodeAll) ;;ₚ restore) ;;ₚ sort
def build (t : Table) := seed t ;;ₚ prepare

structure Sorted (N T : Nat) (y : Ctrl F P) (f : Frontline F P) (ds : List Cue) : Prop where
  perm : ds.Perm (deck f (order f))
  proper : ds.Pairwise (fun a b=>b.target≠a.stem)
  first : y.index 25=post (workBase T N) N
  last : y.index 26=post (workBase T N) N+4*ds.length
  stream : words (tape y) (post (workBase T N) N) ds
  dir : Directory T N y f.desk.s

theorem Copied.directory (c : Copied N T x y)
    (m : Map N T (workBase T N) x f) (lo : 64≤T) : Directory T N y f.desk.s := by
  refine ⟨⟨m.bounded,?_,c.written⟩,?_,?_,?_⟩
  · intro i hi
    refine (c.keep _ (by unfold slot;omega) ?_).trans (m.slotAt i hi)
    intro _ _
    unfold slot;omega
  · intro i hi
    refine (c.keep _ (by unfold owner;omega) ?_).trans (m.ownerAt.prev i hi)
    intro _ _
    unfold slot owner;omega
  · intro i hi
    refine (c.keep _ (by unfold owner;omega) ?_).trans (m.ownerAt.gate i hi)
    intro _ _
    unfold slot owner;omega
  intro i hi
  refine (c.keep _ (by unfold owner;omega) ?_).trans (m.ownerAt.name i hi)
  intro _ _
  unfold slot owner;omega

theorem Steady.frame (g : Steady N (workBase T N) x y) : Surround N T x y := by
  refine ⟨?_,g.field,g.val,g.res⟩
  intro i lo zone
  apply g.keep
  · omega
  unfold workBase at *
  omega
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem prepareRun (a : Station sc u f h₀) (w : Within N f)
    (s : Start N T A x) (rg : Range N T A) (lo : 128≤T)
    (dir : Directory T N x f.desk.s) (sign : Tagged T N x f.mark)
    (showing : Shows N r false f.desk.shelf.rows f.desk.shelf.cols)
    (img : ∀ i,i<N→x.index (A+i)=(r i).code)
    (refs : ∀ i,i∈f.desk.shelf.axes→x.index (roles T N+i)=PortClockShift.code (f.desk.s.g.role i)) :
    ∃ y ds,Runs sc u prepare x y (137*N+27) ∧ Surround N T x y ∧ Sorted N T y f ds := by
  obtain ⟨b,bb,k⟩ := paintRun sc u rg s
  have m := k.read (by omega) a dir sign showing img refs
  have n := (k.frame.keep 1 (by decide) (by omega)).trans s.size
  obtain ⟨c,cc,d⟩ := encodeRun a w m (by omega) n k.root k.origin
  obtain ⟨e,ee,j⟩ := restoreRun sc u d (by omega)
  have g := inputDAG a w
  have sh : Sheet N (workBase T N) e (deck f (order f)) := by
    refine (d.sheet a w).copy (fun _ h=>(g.legal _ h).2.2) ?_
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

#print axioms Copied.directory
#print axioms Steady.frame
#print axioms prepareRun

end PortScrub
