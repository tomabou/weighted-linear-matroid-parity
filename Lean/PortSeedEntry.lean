import PortSeedFound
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

structure Arrival (t : Table) (u : Input F P) (s : Store F) (A J : Nat)
    (x y : Ctrl F P) (h : Harvest F P) : Prop where
  frame : PortCopyFrame.Frame t u x y
  site : Site t u s (scratch t u) A J y h
  window : PortCopyRoster.Window t u (scratch t u) A J y h.board.newGates
  strip : ∃ L, PortCopyWalk.Strip t u y L (scratch t u) J h
  preserve : ∀ k, archive t u.n≤k → k<A →
    (k<queueBase t u ∨ positions t u≤k) → k≠control t u.n+13 →
    (k<J ∨ J+7*h.board.newGates.length≤k) → y.index k=x.index k
  field : ∀ k,RollRoute.reserve t≤k → k<A → y.field k=x.field k
  value : y.value=x.value

theorem Arrival.move (o : Arrival t u s A J x y h) (pc : Nat) :
    Arrival t u s A J x (jump y pc) h := by
  obtain ⟨L,l⟩ := o.strip
  exact ⟨⟨o.frame.alloc,o.frame.keep,o.frame.result⟩,
    ⟨⟨o.site.gap.lo,o.site.gap.hi,o.site.gap.top⟩,o.site.live,⟨o.site.saved.cursor,o.site.saved.stop⟩,
      o.site.deck.move ⟨fun _ _ _=>rfl,rfl⟩,o.site.free⟩,
    ⟨o.window.low,o.window.high,o.window.start,o.window.stop,o.window.sentinel⟩,
    ⟨L,l.order,l.raw,l.past,l.start,l.pre,l.post,l.after⟩,o.preserve,o.field,o.value⟩

theorem enter (sc : Scalars P) (hm : 0<u.m) (le : u.m≤u.n)
    (form : Form t u A J x h.board.newGates) (f : Found (physical u.n) s h R C xs k)
    (o : PortPeelABI.Output t s (physical u.n) (width u.n) (directory t u.n) (queueBase t u)
      xs (tape x) Y) (pc : Nat) (free : Vacant (eval s) h.board.newGates) :
    ∃ y, Runs sc u (command t) (pack x Y pc) y
      (total (physical u.n) R.length h.board.newGates.length) ∧ Arrival t u s A J x y h := by
  have p := form.peeled hm le o.guard pc
  have old : Saved t u (pack x Y pc) (queueBase t u+3*xs.length) (queueBase t u+5*xs.length) :=
    ⟨o.first,o.archive.endWord⟩
  have short : 2*xs.length≤physical u.n := by have := f.slots;rw [f.size];omega
  obtain ⟨y,z,d,site⟩ := buildRun sc (p.plan hm le) o.buffer old o.archive.data f.bounded
    short f.selection free
  have raw := d.raw (p.plan hm le) short
  have f₀ := peelFrame form hm le o.guard pc
  have f₁ := d.frame hm le form.start
  rw [f.size] at z
  refine ⟨y,z,⟨f₀.trans f₁,site,d.window hm le p,
    ⟨_,raw.strip f.order hm le form.start⟩,?_,?_,d.val⟩⟩
  · intro i lo hi a b c
    have low := PortGauge.Deck.floor t u.n
    have bot := bottom t u.n
    have stop := scratchStop t u
    exact (d.keep i (by omega) (by omega) (by omega) b c).trans
      (o.guard.fixed i (by rw [←bot] at lo;exact lo) (Nat.lt_of_lt_of_le hi form.bound) a)
  intro i l r
  exact (congrFun d.field i).trans (o.guard.field i l (Nat.lt_of_lt_of_le r form.bound))

theorem Arrival.prepared (o : Arrival t u s A J x y h)
    (p : Prepared t u q₀ S v s x r₀ q pool e) :
    Prepared t u q₀ S v s y r₀ q pool e := o.frame.move p o.site.live

#print axioms Arrival.move
#print axioms enter
#print axioms Arrival.prepared
end Seed
end PortTwin
