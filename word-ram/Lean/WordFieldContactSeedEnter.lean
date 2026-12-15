import PortSeedEntry
import WordFieldContactSeedCode
import WordFieldContactBitmap
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Assembly at the boundary between the unmodified old chart and
paired-rank installation. The raw walk is restored before installation,
including when the deck is empty. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}

open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortChart.Exit (Harvest)
open StencilClipSpec (agrees)
open PeelArray (Block)
open RollCode (Tape)
variable {R C L : List Nat} {h : Harvest F P} {Y : Tape F}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortPivot (Bid)
open PortRoster (Roster)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v : Book F P} {r₀ : Roster}
  {q₀ : Bid} {pool : List Nat}

theorem enterNumeric (sc : Scalars P) (hm : 0<u.m) (le : u.m≤u.n)
    (form : Form t u A J x h.board.newGates) (sel : Chosen (h.board.tags h.board.matching) h.board.matching h.board.newGates xs)
    (limit : ∀e∈xs,e.1<physical u.n ∧ e.2<physical u.n)
    (short : 2*xs.length≤physical u.n) (order : (flat xs).Perm (h.board.X++h.board.Y))
    (o : PortPeelABI.Output t s (physical u.n) (width u.n) (directory t u.n) (queueBase t u)
      xs (tape x) Y) (pc : Nat) (free : Vacant (eval s) h.board.newGates) :
    ∃ y, Runs sc u (command t) (pack x Y pc) y
      (total (physical u.n) xs.length h.board.newGates.length) ∧ Arrival t u s A J x y h := by
  have p := form.peeled hm le o.guard pc
  have old : Saved t u (pack x Y pc) (queueBase t u+3*xs.length) (queueBase t u+5*xs.length) :=
    ⟨o.first,o.archive.endWord⟩
  obtain ⟨y,z,d,site⟩ := buildRun sc (p.plan hm le) o.buffer old o.archive.data limit
    short sel free
  have raw := d.raw (p.plan hm le) short
  have f₀ := peelFrame form hm le o.guard pc
  have f₁ := d.frame hm le form.start
  refine ⟨y,z,⟨f₀.trans f₁,site,d.window hm le p,
    ⟨_,raw.strip order hm le form.start⟩,?_,?_,d.val⟩⟩
  · intro i lo hi a b c
    have low := PortGauge.Deck.floor t u.n
    have bot := bottom t u.n
    have stop := scratchStop t u
    exact (d.keep i (by omega) (by omega) (by omega) b c).trans
      (o.guard.fixed i (by rw [←bot] at lo;exact lo) (Nat.lt_of_lt_of_le hi form.bound) a)
  intro i l r
  exact (congrFun d.field i).trans (o.guard.field i l (Nat.lt_of_lt_of_le r form.bound))


#print axioms enterNumeric
end Seed
end PortTwin

namespace WordRAM.FieldCPU.ContactSeed
open WordRAM Ordinary Native ParityCode ParityRectRun Lean.Grind
open PortTwin.Seed
open PortChart.Exit (Harvest)
open PortBill (physical)
open PortChart (tape queueBase)
open RollCode (pack Tape)
open StencilPivotQueue (Pairs)
open FiveStore (eval)
open FiveBound (width)
open ChartNative (code)
set_option maxRecDepth 8500
set_option maxHeartbeats 840000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P}
  {S : FiveStore.Store F} {X : Ctrl F P} {Y : Tape F} {xs : Pairs}
  {t : TensorBlocks.Table} {A J b f n ret : Nat}

theorem seedNative (C : Codec F f) (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (ok : h.Contact sc u)
    (form : Form t u A J X h.board.newGates)
    (peeled : PortPeelABI.Output t S (physical u.n) (width u.n) (StencilStartup.directory t u.n) (queueBase t u)
      xs (tape X) Y)
    (only : ParityNonzero.Only (eval S) h.board.X h.board.Y h.board.matching)
    (bounds : ∀i∈h.board.X++h.board.Y,i<physical u.n)
    (exactPairs : xs.Perm (h.board.X.map (fun i=>(i,h.board.matching i))))
    (slots : 5*h.board.X.length+1≤2*physical u.n)
    (free : PortTwin.Vacant (eval S) h.board.newGates)
    (pre : Start (code (command t) front ret back) u (pack X Y front.length) n)
    (retOk : ret≤n)
    (room : Small b (n+total (physical u.n) h.board.X.length h.board.newGates.length)) :
    ∃ y j,Run C ⟨Ordinary.image b C u,weights⟩ (code (command t) front ret back)
      (state C H (pack X Y front.length)) (.step (state C H (jump y ret))) j ∧
      j≤total (physical u.n) h.board.X.length h.board.newGates.length+1 ∧
      Arrival t u S A J X (jump y ret) h ∧
      Start (code (command t) front ret back) u (jump y ret) (n+total (physical u.n) h.board.X.length h.board.newGates.length) := by
  have len : xs.length=h.board.X.length:=exactPairs.length_eq.trans (List.length_map ..)
  obtain ⟨order,lim⟩:=restoredOld ok.exact.2.2.2.1 only bounds exactPairs
  obtain ⟨y,k,o⟩:=enterNumeric sc legal.1 legal.2.1 form (PortTwin.allSelected ok exactPairs)
    lim (by omega) order peeled front.length free
  rw [len] at k
  obtain ⟨j,fee,last,run⟩:=ChartNative.run C H weights front back ret _ (commandClean t) k pre room
  have grow (v : Nat) (hi : v≤n+j) : v≤n+total (physical u.n) h.board.X.length h.board.newGates.length := by omega
  exact ⟨y,j+1,run,by omega,o.move _,⟨⟨by change ret≤_;omega,fun i=>grow _ (last.moves.2 i)⟩,
    grow _ last.prog,grow _ last.rows,grow _ last.pairs,grow _ last.columns⟩⟩

#print axioms seedNative
end WordRAM.FieldCPU.ContactSeed
