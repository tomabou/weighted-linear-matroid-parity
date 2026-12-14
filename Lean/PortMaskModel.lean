import PortMaskSingle
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Numerical labels used by the two deck loops. No orientation or
matched donor is a hypothesis for an actual signed contact. -/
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

def points (w : Books P) (n : Nat) (freshen : Bool) (k : Nat) :=
  if freshen then (2*n+2*k,2*n+2*k+1) else w.link k

def first (p₀ : Nat×Nat) (g : Nat→Bool) := if g p₀.1 then p₀.1 else p₀.2
def second (p₀ : Nat×Nat) (g : Nat→Bool) := if g p₀.1 then p₀.2 else p₀.1

def up (p₀ : Nat×Nat) (g : Nat→Bool) (freshen : Bool) (X Y : List Nat) :=
  if freshen then decide ((Y.filter g).length < (X.filter g).length) else g p₀.1

structure Models (w : Books P) (n : Nat) (X Y : List Nat) (freshen : Bool)
    (k : Nat) (p : Gate Nat) : Prop where
  mask : inside p=w.zones n k
  left : tip p=first (points w n freshen k) (w.zones n k)
  right : bud p=second (points w n freshen k) (w.zones n k)
  mode : p.tipRow=up (points w n freshen k) (w.zones n k) freshen X Y

theorem pointBound (a : Raw N T n w x) (enough : k+n<N/2) (freshen : Bool) :
    (points w n freshen k).1<N ∧ (points w n freshen k).2<N := by
  cases freshen
  · exact a.room _ enough
  simp only [points,if_true];constructor <;> omega

theorem Models.bound (v : Models w n X Y freshen k p)
    (a : Raw N T n w x) (enough : k+n<N/2) : p.row<N ∧ p.col<N := by
  have m:=pointBound a enough freshen
  have h:=v.left
  have b:=v.right
  cases e:p.tipRow <;> cases f:w.zones n k (points w n freshen k).1 <;>
    simp [tip,bud,first,second,e,f] at h b <;> omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem priorModel (ok : h.Contact sc u) (mem : k∈h.board.old) :
    Models h.ledger h.front.desk.vacant h.board.X h.board.Y false k (h.board.gate k) := by
  obtain ⟨r,c,t,m⟩:=prior ok mem
  have l := (h.ledger.retainedAt h.walk).mp mem
  have left := (ok.phase.base.escrow.toNetwork.axes l.1).1
  have e:=h.ledger.oldZone (a:=h.front.desk) left k
  refine ⟨m,?_,?_,?_⟩
  · simp only [tip,t,r,c,first,points,if_neg Bool.false_ne_true,e]
  · simp only [bud,t,r,c,second,points,if_neg Bool.false_ne_true,e]
  simp only [up,points,if_neg Bool.false_ne_true,e,t]

theorem freshModel (ok : h.Contact sc u) (mem : k∈h.board.new) :
    Models h.ledger h.front.desk.vacant h.board.X h.board.Y true k (h.board.active k) := by
  obtain ⟨r,c,t,m,_⟩:=fresh ok mem
  have e : h.ledger.zones h.front.desk.vacant k (2*h.front.desk.vacant+2*k)=
      h.ledger.sets k (h.ledger.link k).1 :=
    congrArg _ (h.ledger.clone h.front.desk.vacant k).1
  refine ⟨m,?_,?_,t⟩
  · simp only [r,first,points,if_true,e,Nat.mul_add]
  simp only [c,second,points,if_true,e,Nat.mul_add]

#print axioms Models.bound
#print axioms priorModel
#print axioms freshModel
end Masks
end PortTwin
