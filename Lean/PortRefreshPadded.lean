import PortSeedPair
import PortSeedTwice
import PortSeedCold
import PortSeedPass
import PortSeedArms
import PortSeedArrange
import PortSeedSkip
import PortSeedFill
import PortSeedWash
import PortSeedPad
import PortSeedKeep
import PortRefreshCold

/-! Physical readback of both the real sender records and every padded
direct/indirect lane after the temporary dimension is restored. -/
namespace PortRefresh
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
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}
open PortClip (Encounter Offered)
variable {ys : List Nat}
open PortSignedCap (Pack Placement BankSafe Advanced beforeContact contactTime)
open PortChart.Exit (Network Ports)
open RollKernel (Recipe)
open PortNativePC (beginAt)
open PortTracked (body)
open PortController (step)
open ParityGuard (Closed)
variable {slots : Nat→Nat} {e : Nat×Nat} {δ : Lex P} {K : Nat}
open PortRecordScale (Source)
open PortRecordArena (Zone)
open PortRecordStart (senders)
open PortBill (lines)

def protectedReg (i : Nat) := (i<58∧i≠11∧i≠35∧i≠38) ∨ 97≤i

abbrev SeedFrame (n R : Nat) (x y : Ctrl F P) :=
  PortSeedPair.Frame x y (cold n R) (clones n R) protectedReg

structure Padded (t : Table) (u : Input F P) (R : Nat) (y : Ctrl F P) (a : Desk F P)
    (cap : Option (Lex P)) (trees : Trees) : Prop extends Filled t u R y a cap trees where
  board : RawBoard t u R y a cap
  base : y.index 80=(zone t u R).Q
  stop : y.index 82=(zone t u R).Q+12*lanes u.n a cap
  total : y.index 70=(zone t u R).Q+12*2^(zone t u R).d
  padding : PortSeedPair.pads y (zone t u R) (lanes u.n a cap) (2^(zone t u R).d)

theorem Filled.positive (g : Filled t u R x a cap trees) : 0<u.n := by
  have h := (g.bank true true).room
  unfold PortRecordBank.cell PortRecordBank.strip PortRecordBank.top at h
  omega

theorem Padded.next (h : Padded t u R y a cap trees) (_wide : 128≤header t)
    (keep : ∀ i,i<58 ∨ 97≤i → z.index i=y.index i)
    (end70 : z.index 70=y.index 70) (base80 : z.index 80=y.index 80)
    (stop82 : z.index 82=y.index 82)
    (val : z.value=y.value) (_field : z.field=y.field) (_res : z.result=y.result) :
    Padded t u R z a cap trees := by
  have lo : 100≤(zone t u R).Q := by
    obtain ⟨l,b,c,_⟩ := h.board.cache.sep.levels;exact Nat.le_trans l (Nat.le_trans b c)
  have min : 101≤heap (physical u.n) R := by have := h.positive;unfold heap physical;omega
  exact ⟨h.toFilled.copy (fun _ i=>keep _ (by omega)) ((keep _ (by decide)).trans h.dim) val,
    h.board.next min (fun _ e=>keep _ (by omega)),base80.trans h.base,stop82.trans h.stop,
    end70.trans h.total,h.padding.copy (fun _ _ _=>keep _ (by omega))⟩

theorem SeedFrame.filled (h : Filled t u R x a cap trees) (fr : SeedFrame u.n R x y) :
    Filled t u R y a cap trees := by
  have hi : 100≤cold u.n R := by have := h.positive;unfold cold physical;omega
  refine h.copy (fun _ m=>fr.keep _ (by unfold protectedReg;omega) (by omega)) ?_ fr.val
  exact (fr.keep 1 (by unfold protectedReg;decide) (by omega)).trans h.dim

theorem WideFrame.restore (f : WideFrame u.n R x y)
    (dim : x.index 1=physical u.n) : SeedFrame u.n R x (setI y 1 (y.index 35)) := by
  refine ⟨?_,f.val,f.field,f.res⟩
  intro i hi lo
  by_cases eq : i=1
  · subst i
    exact f.save.trans dim.symm
  exact (set_ne _ _ eq).trans (f.keep _ (by unfold controls;unfold protectedReg at hi;omega) lo)

#print axioms Filled.positive
#print axioms Padded.next
#print axioms SeedFrame.filled
#print axioms WideFrame.restore

end PortRefresh
