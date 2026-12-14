import PortArmFirst
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One uninterrupted seed and first real discovery. In particular, both
the clock-zero and clock-positive ways of reaching the contact run the
same code with the actual captured pair. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open PortArm.Donor (Stage Tagged Parcel)
open PortChart.Exit.Sweeper (Complete)
open PortChart.Exit.Sweeper.Evict (Trace Stable paired observed)
open PortChart.Exit (Network Books)
open ForestLine.Executable.Desk (Response)
open PortScanArena (location)
open StencilPort (header)
open PortPulseRetire (retired)
variable {ds : List Nat} {post : Store F} {w : Books P} {γ : Nat}

open PortPrefix (size spent diff Extends)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)
open PortDispatchSteps (total)
open PortController (step)
open PortPulseRetire (edge)
variable {reject ret done c deg : Nat} {left right gap tail : Program} {price : Cmd}
open PortPulse (Archive Names waiting book renameAt)
open PortChart.Exit (OpenPhase)
open PortChart.Exit.Sweeper (Clear)
variable {archive : Archive}
open PortPriorityWitness (Seen shiftZero)
open PortClockShift (pair)
open PortLaunch (frontline)
open PortScanRecovered (pool labels roster)
open PortChart.Exit (initial)
open ParityPrice (Lex)
variable {D : Job F P} {δ : Lex P} {prior : PortRosterBootPC.Ready t price D z}


open PortPulse (wakeAt)
open PortArm.Stack (Keep)

abbrev risingBook (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (j : Nat) :=
  wakeAt PortPulse.nil (born prior δ).desk j

abbrev risingDesk (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (i j : Nat) :=
  (prior.toSorted.sample.s.tick δ).wake ((born prior δ).pool j) i j

abbrev AfterWake (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (y : Ctrl F P)
    (i j : Nat) :=
  Circuit t D.u (z.index 2) D.d (labels D) (PortZeroBill.log prior) (PortScanRecovered.start D)
    y (roster D) (risingDesk prior δ i j) (pool z t D) (risingBook prior δ j) D.sc
    (PortPivot.normalized D.u) D.u.rows
    (ParityBud.ends (SinglePortStart.ordinary D.u ++ SinglePortStart.units D.u))
    ((born prior δ).rising i j) (purse prior δ) (noted D.u (risingBook prior δ j))

structure Risen (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (x y : Ctrl F P)
    (i j : Nat) : Prop where
  frame : Keep x y 10 36 (mark D.u.n (z.index 2)) (mark D.u.n (z.index 2)+9*D.N)
  circuit : AfterWake prior δ y i j
  pair : PortClockShift.pair y=(i,j)
  history : History D.sc (prior.toSorted.sample.s.tick δ) (risingDesk prior δ i j)
  stock : ((born prior δ).rising i j).desk.stock < (born prior δ).desk.stock
  clear : Clear ((born prior δ).rising i j)
  signed : Signed D y
  high : y.index 97=z.index 2+24*D.N

theorem Risen.relocate (h : Risen prior δ x y i j) (pc : Nat) :
    Risen prior δ x (jump y pc) i j :=
  ⟨⟨h.frame.same,h.frame.field,h.frame.val,h.frame.res⟩,
    h.circuit.keep ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩ (fun _ _ _=>rfl),
    h.pair,h.history,h.stock,h.clear,h.signed.move rfl,h.high⟩

theorem awaken (h : Seen prior δ x i j) (win : PortClockShift.pair x=(i,j)) :
    ∃ y,Runs D.sc D.u (PortArm.Seed.program t ;;ₚ awakening t) x y (900*D.N+162) ∧
      Risen prior δ x y i j := by
  obtain ⟨v,e,m,w,c,a⟩ := seeded h win
  obtain ⟨y,f,l,k,q,dec,empty⟩ := c.wake a w h.noMeet h.discover
  have dim : D.N=physical D.u.n := rfl
  have lo : 107<mark D.u.n (z.index 2) := by have := D.positive;unfold mark physical;omega
  have frame : Keep x y 10 36 (mark D.u.n (z.index 2)) (mark D.u.n (z.index 2)+9*D.N) :=
    (m.span (by decide) (by decide) (Nat.le_refl _) (by omega)).trans
      (l.span (by decide) (by decide) (Nat.le_refl _) (by omega))
  refine ⟨y,(e.seq f).mono (by unfold wakeFee;omega),frame,k,?_,q,dec,empty,
    h.signed.move frame.val,(frame.same 97 (by decide) (by omega)).trans h.high⟩
  rw [PortClockShift.pair,frame.same _ (by decide) (by omega),frame.same _ (by decide) (by omega)]
  exact win

#print axioms Risen.relocate
#print axioms awaken
end PortClip
