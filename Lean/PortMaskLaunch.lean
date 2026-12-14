import PortMaskPinPC
import PortChartGaugeAxisRun
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A single relocatable launch prefix for the complete mask + clear-axis
    preparation. The tape carries a walk, not two classified arrays. -/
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


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}
open PortGauge.Trim (Placement Words)
open ParityPrice (Lex)
variable {reg : PortGauge.Trim.Region} {chart : Proposal F (Lex P)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortChart (Labels)
open PortPivot (Bid)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v₀ : Book F P}
  {q₀ : Bid} {pool : List Nat}
open PortGauge.Trim
open PeelArray (Block)
open PortRoster.Picks (selected)

open PortChart.Exit (rack reserve graph roster)
open ParityLayout (dr dc)
open ForestLine.Executable (Shelf)

variable {root : Nat}

structure Feed (t : Table) (u : Input F P) (h : Harvest F P) (reg : PortGauge.Trim.Region)
    (x : Ctrl F P) (L : List Nat) (root : Nat) : Prop where
  geo : Geometry t u h reg x
  room : Backup.room (physical u.n) reg (h.board.old++h.board.new).length
  old : x.index (control t u.n+15)=reg.old
  due : charges x h.board.p reg.B (h.board.old++h.board.new)
  order : PortStrips.Board t u root h.front.desk x
  ptr : x.index (control t u.n+16)=PortStrips.base u.n root
  lo : control t u.n+17≤PortStrips.base u.n root
  hi : PortStrips.output u.n root≤reg.T
  data : Block x.index (queueBase t u) L
  len : x.index 22=L.length

def launch (t : Table) := command t ;;ₚ Axis.cmd t
def ceiling (n : Nat) := 2200*(physical n*physical n)

theorem launchRun (ok : h.Contact sc u) (legal : u.Legal)
    (input : Prepared t u q₀ S v₀ s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (perm : L.Perm (h.board.X++h.board.Y)) (feed : Feed t u h reg x L root) :
    ∃z,Runs sc u (launch t) x z (ceiling u.n) ∧
      Prepared t u q₀ S v₀ s z (PortRoster.Picks.selected r₀ L) q pool e ∧
      Axial t u h reg z L ∧ z.field=x.field ∧ z.value=x.value ∧ z.result=x.result := by
  have size:=budget ok input desk perm
  obtain ⟨hi,short⟩:=axisBounds ok input desk feed.geo.place perm
  obtain ⟨y,r,a,o⟩:=commandRun ok legal feed.geo feed.room input desk perm feed.data feed.len
  obtain ⟨z,p,g,d⟩:=Axis.run ok legal feed.geo.place o feed.order feed.ptr feed.lo feed.hi
    perm a.resident.buffer.live.factors.dim
  refine ⟨z,(r.seq p).mono ?_,axisReady a feed.geo.place o.bound g,
    o.retain feed.geo legal feed.room feed.old feed.due g d hi short,g.field.trans o.field,
    g.value.trans o.val,g.result.trans o.res⟩
  unfold Axis.fee ceiling
  rw [Nat.mul_assoc]
  omega

theorem Axial.relocate (p : Axial t u h reg x L) (pc : Nat) :
    Axial t u h reg (jump x pc) L := by
  have a:=p.form
  exact ⟨p.place,⟨a.bound,a.start,a.stop,a.control.keep (fun _ _ _=>rfl),
    a.raw.keep (fun _ _=>rfl),a.sentinel⟩,p.laid.keep p.place (fun _ _ _ _=>rfl),
    wordsKeep p.words (fun _ _ _=>rfl),p.bound,p.old,rawMove p.raw (fun _ _ _=>rfl),
    p.due.move rfl,p.link.move (fun _ _ _=>rfl),p.data,p.len,p.sep,p.backup⟩

theorem Axial.pins (p : Axial t u h reg x L) :
    ptrs x (physical u.n) reg.J (reg.R+physical u.n*h.board.old.length) h.board.new := by
  have b:=(p.laid.address p.place.middle).parts.2
  rw [←p.place.middle] at b
  exact b

#print axioms launchRun
#print axioms Axial.relocate
#print axioms Axial.pins
end Masks
end PortTwin
