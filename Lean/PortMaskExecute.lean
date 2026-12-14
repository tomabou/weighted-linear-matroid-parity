import PortMaskStart
import PortChartGaugeAxial
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One actual fixed program from the visit-list ABI to a replayed
    ambient transaction. Only the first quadratic setup is kept separate
    from the ordinary rank/pivot ledger. -/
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

open PortRoster.Picks (paint)
open PortController (step)
open PortDispatchLedger (body)
open PortRosterPath (Linked)
open PortChart (addr)
open PortCopyWalk (make limit Complete Pinned finalBook)
variable {B₀ : Recipe .rect (2*l) (4*l+1)}
    {ret reject resume root : Nat} {front back pre more : Program} {pro : Cmd}


theorem execute (ok : h.Contact sc u)
    (sched : Schedule (lines u.m u.n) (physical u.n) v₀.log)
    (input : Prepared B₀.tab u q₀ S v₀ s x r₀ q pool sched.record) (desk : q.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : PortLedger.cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) {c : Nat} (hc : PortCopyWalk.minimum B₀≤c) (deg : Nat)
    (site₀ : Linked B₀ ret front back reject resume
      (PortCopyWalk.after (make B₀) (boundary B₀.tab pre)) more)
    (pc : x.pc=addr pre)
    (free : Vacant (eval s) h.board.newGates) (perm : L.Perm (h.board.X++h.board.Y))
    (feed : Feed B₀.tab u h reg x L root) :
    ∃w y s₂ j pairs n,
      Complete B₀.tab u q₀ S v₀ s w (PortRoster.Picks.selected r₀ L) h reg.A reg.J s₂ j pairs resume y ∧
      PortGauge.Trim.Resident B₀.tab u h.board reg y ∧ Backup.Linked (physical u.n) reg y h.board ∧
      y.value=x.value ∧
      Segment (PortController.step (PortDispatchLedger.body B₀ ret front back) sc u) x y n ∧
      n≤ceiling u.n+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v₀ s s₂ h j pairs)) (PortPrefix.spent u.n v₀))
        (PortResidual.tariff B₀ c deg u.n) := by
  obtain ⟨w,z,p,a,val,d⟩:=launchForPeel ok legal input desk perm feed
  obtain ⟨n₀,g,f⟩ := lead site₀ p pc
  have moved := d.relocate (addr (cutIn B₀.tab pre))
  have pin := a.pins
  have ord := a.place.order
  have sizes := a.place.lowerZone legal
  obtain ⟨y,s₂,j,pairs,n,out,⟨i,ar,at₀,still⟩,go,pay⟩ :=
    PortCopyWalk.paidPinned (pre:=cutIn B₀.tab pre) (A:=reg.A) (J:=reg.J)
      ok sched moved.input desk none empty unused legal hc deg site₀ rfl
      moved.form free moved.rows moved.cols moved.arrays
      (pin.move (fun _ l _=>moved.upper _ (by omega)))
  obtain ⟨m,k,e⟩:=PortGauge.Trim.port legal a moved.upper moved.val ar at₀ still
  unfold frontTime at f
  rw [Seed.walkLen ok perm] at f
  have cap := Seed.selectBound (Nat.lt_of_lt_of_le legal.1 legal.2.1) h.board.X.length
  unfold PortCopyWalk.slack at pay
  exact ⟨_,y,s₂,j,pairs,_,out,m,k,e.trans val,PortController.join g go,by omega⟩

#print axioms execute
end Masks
end PortTwin
