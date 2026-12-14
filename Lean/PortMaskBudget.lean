import PortMaskPreserve
import PortCopyScope
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Explicit quadratic ceiling; it includes selection of every visited
    endpoint, the two backups, the raw pivot lookup and all lifted masks. -/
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


theorem chargeBound (hp : 0<n) (hl : l≤physical n) (hd : d≤physical n) :
    charge n l d ≤ 1600*(physical n*physical n) := by
  have lower : 1≤physical n:=by unfold physical;omega
  have big := Nat.mul_le_mul_left (physical n) lower
  rw [Nat.mul_one] at big
  have ll := Nat.mul_le_mul_right (physical n) hl
  have dd := Nat.mul_le_mul_right (physical n) hd
  unfold charge PortRoster.Picks.cost PortRoster.Picks.tariff PortRoster.fee saveFee
    Backup.bill Backup.loadFee PortGauge.Reroll.seekFee total stageFee fee compileFee amount
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,
    Nat.mul_left_comm l 128 (physical n),Nat.mul_left_comm d 38 (physical n),
    Nat.mul_comm (physical n) 4,Nat.mul_comm (physical n) 47,
    Nat.mul_left_comm (physical n) 4 (physical n)]
  omega

theorem budget (ok : h.Contact sc u)
    (input : Prepared t u q₀ S v₀ s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (perm : L.Perm (h.board.X++h.board.Y)) :
    charge u.n L.length (h.board.old++h.board.new).length ≤ 1600*(physical u.n*physical u.n) := by
  have hi:=input.loaded.stock.high
  rw [desk] at hi
  have active:=FiveScanCost.capacity ok.phase.base.armed.ready.table.sparse.1
    (show ∀i,i∈h.front.desk.shelf.axes →i∈List.range (physical u.n)
      from fun i l=>List.mem_range.mpr (hi i l))
  rw [List.length_range,PortCopyLedger.axes ok] at active
  have len:=ok.annotation.all.length_eq
  change (h.board.old++h.board.new).length=h.ledger.cs.length at len
  have nd:=perm.nodup_iff.mpr ok.exact.2.2.2.1
  obtain ⟨r,c⟩:=Seed.member ok
  have lim : PeelArray.bound (physical u.n) L := fun i l=>hi i
    (List.mem_append.mpr ((List.mem_append.mp (perm.subset l)).imp (fun a=>r a) (fun a=>c a)))
  have cap:=FiveScanCost.capacity (xs:=L) nd (show ∀i,i∈L→i∈List.range (physical u.n)
    from fun i l=>List.mem_range.mpr (lim i l))
  rw [List.length_range] at cap
  obtain ⟨hm,le⟩:=input.loaded.space.legal
  exact chargeBound (by omega) cap (by omega)

#print axioms chargeBound
#print axioms budget
end Masks
end PortTwin
