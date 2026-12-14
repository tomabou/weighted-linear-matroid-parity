import PortMaskReceipt
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Re-enter the old-rectangle peel at its precise physical location. -/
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

theorem unchanged (r : Roster) (ls : List Nat) :
    PortRoster.Picks.selected (PortRoster.Picks.selected r ls) ls =
      PortRoster.Picks.selected r ls := by
  funext i
  by_cases m : i∈ls <;> cases e:r i <;>
    simp [PortRoster.Picks.selected,paint,e,m,Slot.pick,Slot.clear]

def frontCmd (t : Table) := launch t ;;ₚ Seed.classify t
def frontTime (n l : Nat) := ceiling n+Seed.selectFee (physical n) l

theorem launchForPeel (ok : h.Contact sc u) (legal : u.Legal)
    (input : Prepared t u q₀ S v₀ s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (perm : L.Perm (h.board.X++h.board.Y)) (feed : Feed t u h reg x L root) :
    ∃y z,Runs sc u (frontCmd t) x z (frontTime u.n L.length) ∧
      Axial t u h reg y L ∧ y.value=x.value ∧
      Seed.Classified t u q₀ S v₀ s y z (PortRoster.Picks.selected r₀ L) q pool e reg.A reg.J h := by
  obtain ⟨y,b,p,a,_,val,_⟩:=launchRun ok legal input desk perm feed
  obtain ⟨z,g,q⟩:=Seed.classifyRun ok p desk a.form perm a.data a.len
  rw [unchanged] at q
  exact ⟨y,z,b.seq g,a,val,q⟩

def cutIn (t : Table) (pre : Program) := PortCopyWalk.after (frontCmd t) pre
def boundary (t : Table) (pre : Program) := PortCopyWalk.after (Seed.leadingPass t) (cutIn t pre)

theorem place (t : Table) (pre : Program) :
    PortCopyWalk.after (frontCmd t ;;ₚ Seed.leadingPass t) pre = boundary t pre := by
  change pre ++ ((frontCmd t).emit (addr pre) ++ (Seed.leadingPass t).emit (addr pre+(frontCmd t).size))=
    PortCopyWalk.after (frontCmd t) pre ++
      (Seed.leadingPass t).emit (addr (PortCopyWalk.after (frontCmd t) pre))
  rw [PortCopyWalk.addrAfter]
  simp only [PortCopyWalk.after,List.append_assoc]

theorem site (a : Recipe .rect (2*l) (4*l+1)) (ret : Nat) (front gap onset : Program)
    (reject resume : Nat) (more : Program) :
    ∃ tail, Linked a ret front (PortRelease.back a ret front gap tail) reject resume
      (PortCopyWalk.after (make a) (boundary a.tab (PortPeelSite.pre a ret front gap onset))) more := by
  rw [←place]
  exact PortCopyWalk.site a ret front gap onset reject resume more _

theorem lead (link : Linked B₀ ret front back reject resume
    (PortCopyWalk.after (make B₀) (boundary B₀.tab pre)) more)
    (p : Runs sc u (frontCmd B₀.tab) x y j) (pc : x.pc=addr pre) :
    ∃ i,Segment (PortController.step (PortDispatchLedger.body B₀ ret front back) sc u) x
      (jump y (addr (cutIn B₀.tab pre))) i ∧ i≤j := by
  obtain ⟨post,w⟩ := link.site.installed
  have full : ∃ rest, PortDispatchLedger.body B₀ ret front back=cutIn B₀.tab pre ++ rest := by
    rw [w]
    simp only [PortReplayAt.place,PortRosterPath.start,PortCopyWalk.after,boundary,cutIn,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨rest,pos⟩ := full
  have len : (PortController.program pre).length=addr pre := by rw [PortChart.progEq,List.length_append];rfl
  obtain ⟨i,h,q⟩ := p (PortController.program pre) rest
  rw [len,show jump x (addr pre)=x from by rw [←pc];rfl,←PortCopyWalk.addrAfter (frontCmd B₀.tab)] at q
  refine ⟨i,?_,h⟩
  rw [PortController.step,pos,PortChart.progEq]
  rw [PortChart.progEq pre] at q
  simp only [cutIn,PortCopyWalk.after,List.append_assoc] at q ⊢
  exact q

#print axioms site
#print axioms launchForPeel
#print axioms lead
end Masks
end PortTwin
