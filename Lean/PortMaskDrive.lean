import PortMaskSeat
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Full mask lift and card production on the signed-contact path.
The sentinel, orientation, expanded masks, and the entire set of
old and new endpoint labels are computed by the command. -/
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

structure Footprint (t : Table) (u : Input F P) (reg : PortGauge.Trim.Region)
    (x y : Ctrl F P) : Prop where
  keep : ∀i,(i<10 ∨ i=22 ∨ 49≤i) → i≠control t u.n+14 →
    (i<reg.M ∨ reg.M+physical u.n≤i) → (i<reg.T ∨ reg.T+physical u.n≤i) →
    (i<reg.B ∨ reg.E<i) → (i<reg.R ∨ reg.A≤i) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Painted (t : Table) (u : Input F P) (h : Harvest F P) (reg : PortGauge.Trim.Region)
    (x y : Ctrl F P) : Prop where
  frame : Footprint t u reg x y
  laid : Laid (physical u.n) reg h.board y
  sentinel : y.index reg.E=reg.J

def run (t : Table) := stage t ;;ₚ walk
def total (N d : Nat) := stageFee N+(amount N d+2)

theorem drive (ok : h.Contact sc u) (v : Geometry t u h reg x) (a : Seat t u h x) :
    ∃y,Runs sc u (run t) x y (total (physical u.n) (h.board.old++h.board.new).length) ∧
      Painted t u h reg x y := by
  have o:=v.place.order
  have first:=v.place.middle
  have last:=v.place.last
  have fit:=v.place.fit
  have sep:=v.sep
  have low:=PortGauge.Reroll.controlFloor t u.n
  obtain ⟨z,r,d,start,target,lastWord⟩:=stageRun sc a.layout a.support v.ctrl v.place.lower
    (by omega) v.links
  obtain ⟨house,drafts₀⟩:=v.house ok a d target
  have lo:=house.lo
  have mid:=house.mid
  have bank:=house.bank
  obtain ⟨y,b,f,old,new⟩:=walkRun sc u house start v.place.maps
    (D:=reg.R) (by omega) first last drafts₀ (f:=h.board.gate) (f':=h.board.active)
    (fun _ m=>priorModel ok m) (fun _ m=>freshModel ok m)
  refine ⟨y,r.seq b,⟨⟨?_,f.field.trans d.field,f.val.trans d.val,
    f.res.trans d.res⟩,⟨old,new⟩,?_⟩⟩
  · intro i s m g h p q
    exact (f.keep i (by omega) g (by omega) (by omega)).trans (d.keep i s m (by omega) h)
  exact (f.keep _ (by omega) (by omega) (by omega) (by omega)).trans lastWord

theorem Painted.base (h₀ : Painted t u h reg x y) (v : Geometry t u h reg x)
    (hm : 0<u.m) (le : u.m≤u.n) :
    reg.M+physical u.n≤reg.B ∧ reg.A≤y.index (header t+1) ∧ Words y (control t u.n) reg := by
  have p:=orderSize hm le t
  have m : reg.M=scratch t u:=v.place.mask
  have o:=v.place.order
  have d:=PortGauge.Reroll.controlEq t u.n
  have floor:=PortGauge.Reroll.controlFloor t u.n
  have l:=PortRoster.bounds t u
  have low : header t+1<reg.M := by rw [m,scratch];omega
  refine ⟨by omega,?_,wordsKeep v.ctrl (fun i r g=>h₀.frame.keep i
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩
  rw [h₀.frame.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact v.bound

theorem Painted.form (h₀ : Painted t u h reg x y) (v : Geometry t u h reg x)
    (hm : 0<u.m) (le : u.m≤u.n) :
    Seed.Form t u reg.A reg.J y h.board.newGates := by
  obtain ⟨lo,a,b⟩:=h₀.base v hm le
  exact h₀.laid.form v.place lo v.sep b a h₀.sentinel

#print axioms drive
#print axioms Painted.form
end Masks
end PortTwin
