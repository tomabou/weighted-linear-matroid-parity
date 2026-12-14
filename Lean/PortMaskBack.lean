import PortMaskLift
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Prepare the actual ordered pre-installation bank, retaining the physical
    name of every original key and of the opposite port for replay. -/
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


structure Kept (t : Table) (u : Input F P) (h : Harvest F P)
    (reg : PortGauge.Trim.Region) (x y : Ctrl F P) : Prop where
  frame : Stroke t u reg x y
  laid : Laid (physical u.n) reg h.board y
  sentinel : y.index reg.E=reg.J
  words : Words y (control t u.n) reg
  link : Backup.Linked (physical u.n) reg y h.board
  bound : reg.A≤y.index (header t+1)

theorem Kept.form (b : Kept t u h reg x y) (v : Geometry t u h reg x)
    (legal : u.Legal) : Seed.Form t u reg.A reg.J y h.board.newGates := by
  have a:=v.place.lowerZone legal
  have z:=v.place.order
  exact b.laid.form v.place (by omega) v.sep b.words b.bound b.sentinel

def save (t : Table) := Backup.cmd t 0 ;;ₚ run t ;;ₚ Backup.cmd t 1

def saveFee (n d : Nat) := Backup.bill n d+(total (physical n) d+Backup.bill n d)

theorem saveRun (ok : h.Contact sc u) (legal : u.Legal) (v : Geometry t u h reg x)
    (room : Backup.room (physical u.n) reg (h.board.old++h.board.new).length)
    (input : Prepared t u q₀ S v₀ s x r₀ q pool e)
    (desk : q.desk=h.front.desk)
    (sel : Shows (physical u.n) r₀ true h.board.X h.board.Y) :
    ∃y,Runs sc u (save t) x y (saveFee u.n (h.board.old++h.board.new).length) ∧
      Kept t u h reg x y := by
  obtain ⟨hm,le⟩:=input.loaded.space.legal
  have ord:=v.place.order
  have sep:=v.sep
  have low:=v.place.lowerZone legal
  have bot:=PortGauge.Reroll.controlFloor t u.n
  have hd:=StencilPivotWindow.ceiling t
  have gap:=room
  unfold Backup.room at gap
  obtain ⟨x',a,b,p,k⟩:=Backup.keysRun sc v room input.resident.buffer.live.factors.dim
  have f : Stroke t u reg x x' := .ofSave b room (by omega)
  have i:=f.prepared v input
  have seat:=Seat.actual ok i desk sel
  obtain ⟨z,g,q⟩:=drive ok p seat
  have d : Stroke t u reg x' z := .ofDrive q.frame (by omega)
  obtain ⟨_,hA,hW⟩:=q.base p hm le
  have m : Backup.Keys (physical u.n) reg z (h.board.old++h.board.new) := by
    apply Backup.tape.move k (by decide)
    intro j l r
    unfold Backup.base at l r
    exact q.frame.keep j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have dim: z.index 1=physical u.n :=
    (d.live p hm le i.resident.buffer).live.factors.dim
  obtain ⟨y,j,c,w,r⟩:=Backup.budsRun sc legal q.laid v.place room hW dim m
  have t₁ : Stroke t u reg z y:=.ofSave c room (by omega)
  refine ⟨y,a.seq (g.seq j),⟨(f.join d).join t₁,w,?_,?_,r,?_⟩⟩
  · exact (c.ix _ (.inr (.inr (by omega))) (.inl (by unfold Backup.base;omega))).trans q.sentinel
  · exact wordsKeep hW (fun j l r=>c.outside v.place.axes room _ (by omega) (by omega))
  have ctr:=PortGauge.Reroll.controlEq t u.n
  rw [c.outside v.place.axes room _ (by omega) (by omega)]
  exact hA

#print axioms saveRun
#print axioms Kept.form
end Masks
end PortTwin
