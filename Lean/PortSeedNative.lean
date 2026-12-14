import PortSeedVisit
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Real static placement and native debit through positional replay. -/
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


theorem place (t : Table) (pre : Program) :
    PortCopyWalk.after (classify t ;;ₚ leadingPass t) pre = prefixAt t pre := by
  change pre ++ ((classify t).emit (addr pre) ++ (leadingPass t).emit (addr pre+(classify t).size))=
    PortCopyWalk.after (classify t) pre ++
      (leadingPass t).emit (addr (PortCopyWalk.after (classify t) pre))
  rw [PortCopyWalk.addrAfter]
  simp only [PortCopyWalk.after,List.append_assoc]

theorem site (B : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, Linked B ret front (PortRelease.back B ret front gap tail) reject resume
      (PortCopyWalk.after (make B) (prefixAt B.tab (PortPeelSite.pre B ret front gap onset))) more := by
  rw [←place]
  exact PortCopyWalk.site B ret front gap onset reject resume more _

theorem native (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared B.tab u q₀ S v s x r₀ q pool sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : PortLedger.cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) {c : Nat} (hc : PortCopyWalk.minimum B≤c) (deg : Nat)
    (link : Linked B ret front back reject resume (PortCopyWalk.after (make B) (prefixAt B.tab pre)) more)
    (pc : x.pc=addr pre) (form : Form B.tab u A J x h.board.newGates)
    (free : Vacant (eval s) h.board.newGates)
    (data : Block x.index (queueBase B.tab u) h.walk) (len : x.index 22=h.walk.length) :
    ∃ w s₂ j pairs,
      Classified B.tab u q₀ S v s x w (PortRoster.Picks.selected r₀ h.walk) q pool sched.record A J h ∧
      let f:=PortCopyWalk.finalBook u v s s₂ h j pairs
      PortPrefix.size v<PortPrefix.size f ∧
      PortNative.Step B ret front back sc u c deg v f
        (PortPrefix.diff (PortPrefix.spent u.n f) (PortPrefix.spent u.n v)) x
        (Complete B.tab u q₀ S v s w (PortRoster.Picks.selected r₀ h.walk) h A J s₂ j pairs resume) := by
  obtain ⟨w,y,s₂,j,pairs,n,d,a,e,pay⟩ :=
    paid ok sched input desk none empty unused legal hc deg link pc form free ok.exact.2.2.1 data len
  obtain ⟨grow,valid,ext⟩ := a.progress
  exact ⟨w,s₂,j,pairs,d,grow,.embedded valid ext e pay a⟩

#print axioms site
#print axioms native
end Seed
end PortTwin
