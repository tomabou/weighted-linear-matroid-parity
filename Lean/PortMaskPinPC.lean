import PortMaskPinBuild
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Physical address preservation lifted through actual positional peeling. -/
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

open PortGauge.Trim (ptrs)
variable {D : Nat}

theorem enterPins (sc : Scalars P) (hm : 0<u.m) (le : u.m≤u.n)
    (form : Form t u A J x h.board.newGates) (f : Found (physical u.n) s h R C xs k)
    (o : PortPeelABI.Output t s (physical u.n) (width u.n) (directory t u.n) (queueBase t u)
      xs (tape x) Y) (pc : Nat) (free : Vacant (eval s) h.board.newGates)
    (pins : ptrs x (physical u.n) J D h.board.new) :
    ∃ y, Runs sc u (command t) (pack x Y pc) y
      (total (physical u.n) R.length h.board.newGates.length) ∧ Arrival t u s A J x y h ∧
      ptrs y (physical u.n) J D h.board.new := by
  have p := form.peeled hm le o.guard pc
  have old : Saved t u (pack x Y pc) (queueBase t u+3*xs.length) (queueBase t u+5*xs.length) :=
    ⟨o.first,o.archive.endWord⟩
  have short : 2*xs.length≤physical u.n := by have := f.slots;rw [f.size];omega
  have pins₁ : ptrs (pack x Y pc) (physical u.n) J D h.board.new := by
    have hi:=form.start
    have top:=form.bound
    have stop:=form.stop
    have f₁:=Seed.space t u hm le
    have bot:=Seed.bottom t u.n
    have span:=PortGauge.Deck.span t u.n
    have low:=Seed.floor t u
    have mid:=(Masks.gatesLength h.board).2.1
    have low' : StencilPivotCursor.key (directory t u.n) (physical u.n)+2≤queueBase t u:=low
    have pos : positions t u=queueBase t u+2*physical u.n:=rfl
    rw [mid] at stop
    exact pins.move (fun i l r=>o.guard.fixed _ (by omega) (Nat.lt_of_lt_of_le (by omega) top) (.inr (by omega)))
  obtain ⟨y,z,d,site,P₁⟩ := buildWithPins sc (p.plan hm le) o.buffer old o.archive.data f.bounded
    short f.selection free (Masks.gatesLength h.board).2.1.symm pins₁
  have raw := d.raw (p.plan hm le) short
  have f₀ := peelFrame form hm le o.guard pc
  have f₁ := d.frame hm le form.start
  rw [f.size] at z
  refine ⟨y,z,⟨f₀.trans f₁,site,d.window hm le p,
    ⟨_,raw.strip f.order hm le form.start⟩,?_,?_,d.val⟩,P₁⟩
  · intro i lo hi a b c
    have low := PortGauge.Deck.floor t u.n
    have bot := bottom t u.n
    have stop := scratchStop t u
    exact (d.keep i (by omega) (by omega) (by omega) b c).trans
      (o.guard.fixed i (by rw [←bot] at lo;exact lo) (Nat.lt_of_lt_of_le hi form.bound) a)
  intro i l r
  exact (congrFun d.field i).trans (o.guard.field i l (Nat.lt_of_lt_of_le r form.bound))

theorem segmentPins (ok : h.Contact sc u) (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (prior : Prepared t u q₀ S v s x r₀ q pool sched.record) (desk : q.desk=h.front.desk)
    (form : Form t u A J x h.board.newGates) (free : Vacant (eval s) h.board.newGates)
    (rows : R.Perm h.board.X) (cols : C.Perm h.board.Y) (data : Arrays t u x R C)
    (pins : ptrs x (physical u.n) J D h.board.new)
    (p back : Program) :
    ∃ y j, Segment (ParityCode.code (p++(leadingPass t).emit p.length++back) sc u)
      (jump x p.length) (jump y (p.length+(leadingPass t).size)) j ∧
      j≤fee t u.n h.board.X.length h.board.newGates.length ∧ Arrival t u s A J x y h ∧
      ptrs y (physical u.n) J D h.board.new := by
  obtain ⟨xs,k,f⟩ := find ok sched prior desk rows cols
  let pc := p.length+PortPeelLead.size t
  let tail := (command t).emit pc ++ back
  obtain ⟨Y,i,old,e,out⟩ := PortPeelLead.segment sc u x p tail prior.resident.buffer
    (PortDispatch.capacity u.n) data f.slots f.nodup f.supported f.limit f.result
  obtain ⟨hm,le⟩ := prior.loaded.space.legal
  obtain ⟨y,r,a⟩ := enterPins sc hm le form f out pc free pins
  obtain ⟨j,g,next⟩ := r (p++PortPeelLead.code t p.length) back
  rw [List.length_append,PortPeelLead.length] at next
  simp only [leadingPass,peel,seq,pc,tail,List.append_assoc,Nat.add_assoc] at old next ⊢
  refine ⟨y,i+j,QuadDetCompiler.join old next,?_,a⟩
  unfold fee
  rw [←rows.length_eq]
  exact Nat.add_le_add e g

#print axioms segmentPins
end Seed
end PortTwin
