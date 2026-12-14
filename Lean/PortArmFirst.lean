import PortArmStartup
import PortPriorityWitness
import PortPulseHarvest
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The first decoded discovery starts the actual owner and stack machine.
The two clock branches share the same six-word capture ABI; no preloaded
family directory or guessed first debit is assumed. -/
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

abbrev born (_prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) :=
  (frontline D.u D.sc t z).shift δ

def purse (_prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) : Books P :=
  if δ=0 then PortChart.Exit.initial D.u z else
    (PortChart.Exit.initial D.u z).tick (frontline D.u D.sc t z).desk (frontline D.u D.sc t z).mark δ

abbrev Starting (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (x : Ctrl F P) :=
  Circuit t D.u (z.index 2) D.d (labels D) (PortZeroBill.log prior) (PortScanRecovered.start D)
    x (roster D) (prior.toSorted.sample.s.tick δ) (pool z t D) PortPulse.nil D.sc
    (PortPivot.normalized D.u) D.u.rows
    (ParityBud.ends (SinglePortStart.ordinary D.u ++ SinglePortStart.units D.u))
    (born prior δ) (purse prior δ) (pending D.u PortPulse.nil)

theorem firstPhase (h : Seen prior δ x i j) :
    OpenPhase D.sc D.u (born prior δ) (purse prior δ) := by
  have p : OpenPhase D.sc D.u (frontline D.u D.sc t z) (PortChart.Exit.initial D.u z) :=
    by have e := OpenPhase.actual prior.toSorted.start; exact e
  by_cases e : δ=0
  · rw [born,purse,if_pos e,e,shiftZero]
    exact p
  have cl := h.silent.resolve_left e
  obtain ⟨pos,timed⟩ := h.date.resolve_left e
  rw [prior.toSorted.exactTime] at timed
  rw [born,purse,if_neg e]
  exact p.keep (.move p.base cl (by rw [Books.capFree p.forward];exact timed) pos)

theorem seeded (h : Seen prior δ x i j) (win : pair x=(i,j)) :
    ∃ y,Runs D.sc D.u (PortArm.Seed.program t) x y (466*D.N+81) ∧
      SeedFrame D.u (z.index 2) x y ∧ pair y=(i,j) ∧
      Starting prior δ y ∧ Clear (born prior δ) := by
  have c : Complete (born prior δ) (PortScanRecovered.start D) :=
    ⟨⟨h.prepared.matrix,.initial _⟩,.initial _⟩
  have a : Names (lines D.u.m D.u.n) (born prior δ) PortPulse.nil :=
    by have e := PortPulse.allocated prior.toSorted.start; exact e
  have l : Linked D.u (PortZeroBill.log prior) PortOuterDebit.record :=
    ⟨PortOuterDebit.schedule D.u.m D.u.n (PortPivot.phase2 D.u D.d).M
       (PortZeroBill.note prior).shot (PortLaunch.canonicalAxes D).1,rfl⟩
  obtain ⟨y,e,m,q⟩ := seedCircuit h.prepared h.session h.arena c h.zero a
    (firstPhase h) l ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
  refine ⟨y,e,m,?_,q,?_⟩
  · have lo := D.positive
    have l : 107<mark D.u.n (z.index 2) := by unfold mark physical;omega
    rw [PortClockShift.pair,m.same _ (by decide) (by omega),m.same _ (by decide) (by omega)]
    exact win
  intro i r ok
  have e : (none:Option Nat)=some r := ok.2.1
  contradiction

#print axioms firstPhase
#print axioms seeded
end PortClip
