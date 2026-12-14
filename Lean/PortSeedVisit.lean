import PortSeedClassify
import PortCopyBatch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Composition with the real support scanner, installed matrix
controller and its terminal positional replay. -/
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
open PortRoster (Roster Layout Encoded Shows)
open PortRoster.Picks (selected)
open PortBitmap (order)
open ParityPriceDigits (count)
open PortController (step)
open PortDispatchLedger (body)
open PortRosterPath (Linked)
open PortChart (addr)
open PortCopyWalk (after make limit Complete)
variable {B : Recipe .rect (2*l) (4*l+1)}
    {ret reject resume : Nat} {front back pre more : Program} {pro : Cmd}

theorem Classified.relocate (h₀ : Classified t u q₀ S v s x y r₀ q pool e A J h) (pc : Nat) :
    Classified t u q₀ S v s x (jump y pc) r₀ q pool e A J h := by
  have f : PortCopyFrame.Frame t u y (jump y pc) := ⟨Nat.le_refl _,fun _ _ _ _=>rfl,rfl⟩
  have a := h₀.form
  refine ⟨f.move h₀.input h₀.input.resident.buffer,
    ⟨a.bound,a.start,a.stop,a.control.keep (fun _ _ _=>rfl),a.raw.keep (fun _ _=>rfl),a.sentinel⟩,
    h₀.rows,h₀.cols,h₀.arrays,h₀.upper,h₀.field,h₀.val,h₀.res⟩

def prefixAt (t : Table) (pre : Program) :=
  PortCopyWalk.after (leadingPass t) (PortCopyWalk.after (classify t) pre)

theorem initial (link : Linked B ret front back reject resume
    (PortCopyWalk.after (make B) (prefixAt B.tab pre)) more)
    (p : Runs sc u (classify B.tab) x y j) (pc : x.pc=addr pre) :
    ∃ i,Segment (PortController.step (PortDispatchLedger.body B ret front back) sc u) x
      (jump y (addr (PortCopyWalk.after (classify B.tab) pre))) i ∧ i≤j := by
  obtain ⟨post,w⟩ := link.site.installed
  have full : ∃ rest, PortDispatchLedger.body B ret front back=PortCopyWalk.after (classify B.tab) pre ++ rest := by
    rw [w]
    simp only [PortReplayAt.place,PortRosterPath.start,PortCopyWalk.after,prefixAt,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨rest,pos⟩ := full
  have len : (PortController.program pre).length=addr pre := by rw [PortChart.progEq,List.length_append];rfl
  obtain ⟨i,h,q⟩ := p (PortController.program pre) rest
  rw [len,show jump x (addr pre)=x from by rw [←pc];rfl,←PortCopyWalk.addrAfter (classify B.tab)] at q
  refine ⟨i,?_,h⟩
  rw [PortController.step,pos,PortChart.progEq]
  rw [PortChart.progEq pre] at q
  simp only [PortCopyWalk.after,List.append_assoc] at q ⊢
  exact q

theorem run (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u q₀ S v s x r₀ q pool sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : PortLedger.cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) {c : Nat} (hc : 772+PortPeelSalary.minimum B.tab≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (PortCopyWalk.after (make B) (prefixAt B.tab pre)) more)
    (pc : x.pc=addr pre) (form : Form B.tab u A J x h.board.newGates)
    (free : Vacant (eval s) h.board.newGates)
    (perm : L.Perm (h.board.X++h.board.Y))
    (data : Block x.index (queueBase B.tab u) L) (len : x.index 22=L.length) :
    ∃ w y s₂ j pairs n,
      Classified B.tab u q₀ S v s x w (PortRoster.Picks.selected r₀ L) q pool sched.record A J h ∧
      Complete B.tab u q₀ S v s w (PortRoster.Picks.selected r₀ L) h A J s₂ j pairs resume y ∧
      Segment (PortController.step (PortDispatchLedger.body B ret front back) sc u) x y n ∧
      n≤selectFee (physical u.n) (2*h.board.X.length)+
        limit B (fee B.tab u.n h.board.X.length h.board.newGates.length) c deg u h v s s₂ j pairs := by
  obtain ⟨w,e,d⟩ := classifyRun ok input desk form perm data len
  obtain ⟨n₀,g,f⟩ := initial link e pc
  have moved := d.relocate (addr (PortCopyWalk.after (classify B.tab) pre))
  obtain ⟨y,s₂,j,pairs,n,a,exec,pay⟩ := PortCopyWalk.runWith
    (pro:=leadingPass B.tab) (pre:=PortCopyWalk.after (classify B.tab) pre)
    (A:=A) (J:=J) ok sched moved.input desk none empty unused legal hc deg link rfl
    (segment ok sched moved.input desk moved.form free moved.rows moved.cols moved.arrays)
  rw [walkLen ok perm] at f
  exact ⟨_,y,s₂,j,pairs,_,moved,a,PortController.join g exec,by omega⟩

theorem paid (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u q₀ S v s x r₀ q pool sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : PortLedger.cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) {c : Nat} (hc : PortCopyWalk.minimum B≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (PortCopyWalk.after (make B) (prefixAt B.tab pre)) more)
    (pc : x.pc=addr pre) (form : Form B.tab u A J x h.board.newGates)
    (free : Vacant (eval s) h.board.newGates)
    (perm : L.Perm (h.board.X++h.board.Y))
    (data : Block x.index (queueBase B.tab u) L) (len : x.index 22=L.length) :
    ∃ w y s₂ j pairs n,
      Classified B.tab u q₀ S v s x w (PortRoster.Picks.selected r₀ L) q pool sched.record A J h ∧
      Complete B.tab u q₀ S v s w (PortRoster.Picks.selected r₀ L) h A J s₂ j pairs resume y ∧
      Segment (PortController.step (PortDispatchLedger.body B ret front back) sc u) x y n ∧
      n≤PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (PortCopyWalk.finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff B c deg u.n) := by
  obtain ⟨w,e,d⟩ := classifyRun ok input desk form perm data len
  obtain ⟨n₀,g,f⟩ := initial link e pc
  have moved := d.relocate (addr (PortCopyWalk.after (classify B.tab) pre))
  obtain ⟨y,s₂,j,pairs,n,a,exec,pay⟩ := PortCopyWalk.paid (pre:=PortCopyWalk.after (classify B.tab) pre)
    (A:=A) (J:=J) ok sched moved.input desk none empty unused legal hc deg link rfl
    moved.form free moved.rows moved.cols moved.arrays
  rw [walkLen ok perm] at f
  have cap := selectBound (Nat.lt_of_lt_of_le legal.1 legal.2.1) h.board.X.length
  unfold PortCopyWalk.slack at pay
  exact ⟨_,y,s₂,j,pairs,_,moved,a,PortController.join g exec,by omega⟩

#print axioms paid
#print axioms Classified.relocate
#print axioms run
end Seed
end PortTwin
