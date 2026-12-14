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
import PortRefreshSeedRun

/-! Disjoint, preallocated epoch workspace.  The actual previous
matrix and roster bounds can be used; relocation above the persistent
banks is not assumed free and is entirely inside the existing limit. -/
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

theorem reserveBound (n R : Nat) : clones n R≤PortScanArena.limit n R := by
  by_cases z : n=0
  · subst n;exact Nat.le_add_right _ _
  have hi := FiveBound.width_pos (n:=n) (by omega)
  have hn : 0<physical n := by unfold physical;omega
  have room : 560≤physical n*(FiveBound.width n*PortScanGrow.factor) := by
    refine Nat.le_trans ?_ (Nat.le_mul_of_pos_left _ hn)
    unfold PortScanGrow.factor;omega
  unfold clones PortScanArena.limit PortScanGrow.capacity
  rw [Nat.mul_comm 560]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ room) _

theorem SeedFrame.protect (c : SeedFrame u.n R x y) (wide : 128≤header t) :
    Protected t u R x y := by
  have := reserveBound u.n R
  refine ⟨?_,fun i _=>congrFun c.field i,fun i _ _=>congrFun c.val i,c.res⟩
  intro i lo _ high
  exact c.keep i (by unfold protectedReg;omega) (by unfold cold;omega)

theorem SeedFrame.chart (c : SeedFrame u.n R x y)
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀) (wide : 128≤header t) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  have := PortRole.space h.arena wide
  exact h.keep (c.protect wide) (fun i lo hi=>c.keep _
    (by unfold protectedReg;unfold mark at lo;omega) (by unfold cold;unfold mark at hi;omega))

theorem SeedFrame.plan (c : SeedFrame u.n R x y) (h : Plan t u R x r a) (wide : 128≤header t) :
    Plan t u R y r a := by
  have stay : Resident t u R x y :=
    fun i hi=>c.keep _ (by unfold protectedReg;omega)
      (by have := h.geo wide;unfold cold;omega)
  exact h.relocated stay (by
    intro i l
    rw [←h.prices i l]
    unfold PortDeadlineMerge.key;rw [c.val])

def stage (t : Table) := redraw t ;;ₚ seed

theorem staged (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t) (old : Words u.n R x f.desk) (prices : Prices t u x f.desk)
    (cap : Option (Lex P)) (size : f.desk.shelf.axes.length≤4*(8*u.n)) :
    ∃ z, ∃ trees : Trees,Runs sc u (stage t) x z
      (300*physical u.n*packet t u.n+1000*physical u.n) ∧
      (∃ y,Frame t u R x y ∧ SeedFrame u.n R y z) ∧
      Padded t u R z f.desk cap trees ∧
      Circuit t u R d S v s z r q xs archive sc A rs E f w z₀ ∧
      Plan t u R z r f.desk := by
  obtain ⟨y,trees,c,m,g,f₁,a₁,h₁⟩ := run h wide old prices cap
  have p := initial f₁ a₁ h₁
  obtain ⟨z,e,b,o⟩ := seedRun sc p g wide size
  exact ⟨z,trees,c.seq e,⟨y,m,b⟩,o,b.chart f₁ wide,b.plan p wide⟩

#print axioms reserveBound
#print axioms SeedFrame.protect
#print axioms SeedFrame.chart
#print axioms SeedFrame.plan
#print axioms staged

end PortRefresh
