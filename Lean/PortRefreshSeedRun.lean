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
import PortRefreshPadded

/-! From the full panel to the exact cold lane image. This requires
no assumption about old space above the bank: the caller reserves
the new heap before starting this epoch's clone allocator. -/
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

def seed := (plant ;;ₚ PortSeedPair.pad) ;;ₚ reset

theorem seedRun (sc : Scalars P) (h : Plan t u R x r a) (g : Filled t u R x a cap trees)
    (wide : 128≤header t) (bound : a.shelf.axes.length≤4*(8*u.n)) :
    ∃ z,Runs sc u seed x z (1000*physical u.n) ∧ SeedFrame u.n R x z ∧
      Padded t u R z a cap trees := by
  obtain ⟨y,c,d,b⟩ := plantRun sc h g wide bound
  have min : 100≤cold u.n R := by have := g.positive;unfold cold physical;omega
  have lo : 101≤heap (physical u.n) R := by have := g.positive;unfold heap physical;omega
  have high := h.wide g wide bound d
  have len := Wide.length high g d min
  obtain ⟨v,k,pre,stop⟩ := PortSeedPair.skipRun sc u high len
  have capN : lanes u.n a cap ≤ 2^(zone t u R).d := by
    have e : 2*lanes u.n a cap≤(zone t u R).size := b.capacity
    rw [PortRecordArena.Zone.size,PortRecordArena.Zone.depth,Nat.pow_succ] at e
    omega
  obtain ⟨l,m,o,_⟩ := b.cache.sep.levels
  obtain ⟨z,j,f⟩ := PortSeedPair.writeRun sc u pre stop (Nat.le_trans l (Nat.le_trans m o)) capN
  have r₀ : (zone t u R).R=cold u.n R := origin u.n R
  have r₁ : (zone t u R).R≤(zone t u R).Q := Nat.le_trans m o
  have start : cold u.n R≤(zone t u R).Q+12*lanes u.n a cap := by omega
  have endCap := (reserved (queueBase t u) R g.positive).2
  have frame := d.extend f.toFrame start endCap min
  have stable := frame.restore g.dim
  have done : RawBoard t u R z a cap := f.board (by have := g.positive;omega) lo b
  let last := setI z 1 (z.index 35)
  have keep (i) (hi : 100≤i) : last.index i=z.index i := set_ne _ _ (by omega)
  have localRun : Runs sc u reset z last 1 := straight sc u z _
  have padRun : Runs sc u PortSeedPair.pad y z (48*(64*(8*u.n))) := by
    refine (k.seq j).mono ?_
    have pos := g.positive
    have up := (PortRecordScale.extent (n:=8*u.n) (by omega)).2
    change 64*PortRecordScale.width (8*u.n)+22*lanes u.n a cap+25+
      (53*(PortRecordScale.width (8*u.n)-lanes u.n a cap)+2)≤_
    change lanes u.n a cap≤PortRecordScale.width (8*u.n) at capN
    omega
  refine ⟨last,((c.seq padRun).seq localRun).mono (by have := g.positive;unfold physical;omega),
    stable,SeedFrame.filled g stable,done.next lo keep,f.base,f.stop,f.total,?_⟩
  exact f.data.copy (fun i l₁ _=>keep i (Nat.le_trans min (Nat.le_trans start l₁)))

#print axioms seedRun

end PortRefresh
