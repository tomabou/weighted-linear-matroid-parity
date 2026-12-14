import PortScrubPhase
import PortFreshHold

/-! Deterministic loop on the actual emitted stream. The driver's
physical Store at exit is *identical* to that of the canonical edit
sequence, not just equal on active matrix coordinates. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortScanArena (lift liftRun)
open FiveBound (width)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Exit.Sweeper (Pass)

def execute (t : Table) := lift (program t)

structure Written (t : Table) (u : Input F P) (x y : Ctrl F P) (s : Store F) : Prop where
  buffer : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape y)
  frame : StencilRelink.Frame t (physical u.n) (directory t u.n) (tape x) (tape y)
  val : y.value=x.value
  res : y.result=x.result

theorem Sorted.input (h : Sorted (physical u.n) (mark u.n R) x f ds)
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

theorem driverRun (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (silent : f.desk.s.Calm f.desk.shelf.M)
    (sr : Sorted (physical u.n) (mark u.n R) x f ds) :
    ∃ y postS,Runs sc u (execute t) x y (price t (width u.n) (deck f (order f)).length) ∧
      Written t u x y postS ∧ Plays (physical u.n) s (deck f (order f)) postS ∧
      Pass sc u w f (order f) (sweep f) ∧ Clear (sweep f) ∧ Complete (sweep f) postS := by
  have stage := h.phase.base
  obtain ⟨trail,clear,_⟩ := doneOnce stage silent
  obtain ⟨postS,path,fin,_⟩ := trail.plays h.complete.1 (bounded h)
  have p := PortCue.shuffle stage sr.perm sr.proper path
  have room : physical u.n≤64*width u.n*width u.n := by
    rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover u.n)
  obtain ⟨z,c,buff,fr,_⟩ := PortChart.Exit.Sweeper.Driver.loop p
    h.prepared.resident.buffer room (sr.input h.arena)
  rw [sr.perm.length_eq] at c
  exact ⟨RollCode.pack x z x.pc,postS,liftRun sc u c,⟨buff,fr,rfl,rfl⟩,
    path,trail,clear,supported h.complete trail path fin⟩

theorem Written.free (p : Written t u x y postS) (h : Arena t u R x) (i : Nat)
    (lo : PortScanArena.key t u.n≤i) (hi : i<PortScanArena.limit u.n R) : y.index i=x.index i :=
  p.frame.free i lo (Nat.lt_of_lt_of_le hi h.safe)

theorem Written.region (p : Written t u x y postS) (h : Arena t u R x) (i : Nat)
    (lo : R≤i) (hi : i<R+512*physical u.n) : y.index i=x.index i := by
  have e := PortScanArena.below t u
  have a := h.above
  exact p.free h i (by omega) (Nat.lt_of_lt_of_le hi (PortScanArena.band _ _))

theorem Written.arena (p : Written t u x y postS) (h : Arena t u R x) : Arena t u R y := by
  have e := PortScanArena.below t u
  have a := h.above
  have l := PortScanArena.band u.n R
  exact ⟨a,Nat.le_trans h.safe p.frame.base,
    (p.free h _ (by omega) (by omega)).trans h.first,
    (p.free h _ (by omega) (by omega)).trans h.last⟩

theorem Written.same (p : Written t u x y postS) (h : Arena t u R x) : PortRole.Same u.n R x y := by
  intro i a b
  unfold PortRole.bank at a b
  exact p.region h _ (by omega) (by omega)

theorem Written.data (p : Written t u x y postS) (h : Arena t u R x)
    (old : Encoded t u r x) : Encoded t u r y := by
  have e := PortScanArena.below t u
  have a := h.above
  have l := PortScanArena.band u.n R
  have b := PortFreshBank.before t u
  have c : PortFreshBank.base t u=extent t u+64*u.n := rfl
  have k : archive t u.n≤extent t u := by unfold extent positions queueBase flags;omega
  intro i hi
  exact (p.free h _ (by omega) (by unfold PortFreshBank.top at a;omega)).trans (old i hi)

#print axioms Sorted.input
#print axioms driverRun
#print axioms Written.free
#print axioms Written.region
#print axioms Written.arena
#print axioms Written.same
#print axioms Written.data

end PortScrub
