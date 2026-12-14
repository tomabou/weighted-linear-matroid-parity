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
import PortRefreshWide

/-! Freeze all banks below the next tournament. Reserve every heap
word and every 6-word record, including padded records, before a
single clone address is used. -/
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

abbrev RawBoard (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P)
    (a : Desk F P) (cap : Option (Lex P)) :=
  PortSeedPair.Board x (8*u.n) (heap (physical u.n) R) (queueBase t u)
    (mouths u.n a cap true) (mouths u.n a cap false)

theorem origin (n R : Nat) :
    PortSeedPair.floor (8*n) (heap (physical n) R)=cold n R := by
  unfold PortSeedPair.floor heap cold physical;omega

theorem reserved (p R : Nat) (pos : 0<n) :
    let g := PortSeedPair.area (8*n) (heap (physical n) R) p
    cold n R=g.R ∧ g.Q+12*(2^g.d)≤clones n R := by
  intro g
  have b := PortSeedPair.Filled.space (p:=p) (R:=heap (physical n) R) (n:=8*n) (by omega)
  refine ⟨(origin n R).symm,Nat.le_trans b ?_⟩
  unfold heap physical clones;unfold physical;omega

theorem WideFrame.extend (g : WideFrame n R x y) {l h : Nat}
    (f : PortSeedPair.Frame y z l h PortSeedPair.fixed)
    (lo : cold n R ≤ l) (hi : h ≤ clones n R) (start : 100≤cold n R) :
    WideFrame n R x z :=
  ⟨⟨fun i m d=>(f.keep _ (by unfold PortSeedPair.fixed;unfold controls at m;omega)
    (by omega)).trans (g.keep _ m d),f.val.trans g.val,f.field.trans g.field,f.res.trans g.res⟩,
   (f.keep 35 (by unfold PortSeedPair.fixed;decide) (by omega)).trans g.save,
   (f.keep 1 (by unfold PortSeedPair.fixed;decide) (by omega)).trans g.scale⟩

def plant := widen ;;ₚ PortSeedPair.plant

theorem plantRun (sc : Scalars P) (h : Plan t u R x r a) (g : Filled t u R x a cap trees)
    (wide : 128≤header t) (bound : a.shelf.axes.length≤4*(8*u.n)) :
    ∃ y,Runs sc u plant x y (611*physical u.n+6) ∧ WideFrame u.n R x y ∧
      RawBoard t u R y a cap := by
  obtain ⟨z,k,c⟩ := widenRun sc u R g.dim
  have w := h.wide g wide bound c
  obtain ⟨y,e,f₁,board⟩ := PortSeedPair.plantRun sc u w
  have := h.geo wide
  exact ⟨y,(k.seq e).mono (by unfold physical;omega),
    c.extend f₁ (Nat.le_of_eq (origin _ _).symm)
      (by unfold heap clones physical;omega) (by unfold cold;omega),board⟩

theorem Wide.length (w : Wide t u R y a cap)
    (h : Filled t u R x a cap trees) (f : WideFrame u.n R x y) (low : 100≤cold u.n R) :
    y.index 27+lanes u.n a cap=y.index 30 := by
  have key : y.index 28=y.index 29 := by
    rw [f.keep _ (by unfold controls;decide) (by omega),f.keep _ (by unfold controls;decide) (by omega),h.send.link]
  unfold lanes
  rw [←Nat.add_assoc,w.rows.length,key,w.cols.length]

#print axioms origin
#print axioms reserved
#print axioms WideFrame.extend
#print axioms plantRun
#print axioms Wide.length

end PortRefresh
