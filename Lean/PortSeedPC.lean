import PortSeedEntry
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Physical, relocatable solver and donor pass. Its input is two raw
selected axis streams in any order; its program is fixed by t alone. -/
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

def peel (t : Table) : Cmd :=
  ⟨PortPeelLead.size t,PortPeelLead.code t,PortPeelLead.length t⟩
def leadingPass (t : Table) := peel t ;;ₚ command t
def fee (t : Table) (n L d : Nat) :=
  PortPeelLead.fee t (physical n) (width n) L+total (physical n) L d

abbrev Arrays (t : Table) (u : Input F P) (x : Ctrl F P) (R C : List Nat) :=
  PortPeelABI.Input t (physical u.n) (directory t u.n) (queueBase t u) R C (tape x)

theorem segment (ok : h.Contact sc u) (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (prior : Prepared t u q₀ S v s x r₀ q pool sched.record) (desk : q.desk=h.front.desk)
    (form : Form t u A J x h.board.newGates) (free : Vacant (eval s) h.board.newGates)
    (rows : R.Perm h.board.X) (cols : C.Perm h.board.Y) (data : Arrays t u x R C)
    (p back : Program) :
    ∃ y j, Segment (ParityCode.code (p++(leadingPass t).emit p.length++back) sc u)
      (jump x p.length) (jump y (p.length+(leadingPass t).size)) j ∧
      j≤fee t u.n h.board.X.length h.board.newGates.length ∧ Arrival t u s A J x y h := by
  obtain ⟨xs,k,f⟩ := find ok sched prior desk rows cols
  let pc := p.length+PortPeelLead.size t
  let tail := (command t).emit pc ++ back
  obtain ⟨Y,i,old,e,out⟩ := PortPeelLead.segment sc u x p tail prior.resident.buffer
    (PortDispatch.capacity u.n) data f.slots f.nodup f.supported f.limit f.result
  obtain ⟨hm,le⟩ := prior.loaded.space.legal
  obtain ⟨y,r,a⟩ := enter sc hm le form f out pc free
  obtain ⟨j,g,next⟩ := r (p++PortPeelLead.code t p.length) back
  rw [List.length_append,PortPeelLead.length] at next
  simp only [leadingPass,peel,seq,pc,tail,List.append_assoc,Nat.add_assoc] at old next ⊢
  refine ⟨y,i+j,QuadDetCompiler.join old next,?_,a⟩
  unfold fee
  rw [←rows.length_eq]
  exact Nat.add_le_add e g

theorem fees (t : Table) (hn : 0<n) (L d : Nat) :
    fee t n L d ≤ PortPeelSalary.fee t (physical n) (width n) L+
      200*((L+1)*physical n)+200*(d*physical n) := by
  have pos : 0<physical n := Nat.mul_pos (by decide : 0<64) hn
  have b := bound pos L d
  unfold fee PortPeelLead.fee PortPeelSalary.fee
  omega

#print axioms segment
#print axioms fees
end Seed
end PortTwin
