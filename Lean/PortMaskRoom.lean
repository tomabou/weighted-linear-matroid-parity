import PortMaskBudget
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Equality of pre- and post-transaction label cardinality. Thus all
    rack labels and the key/bud backup occupy disjoint physical banks. -/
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


theorem sizeEquiv (ok : h.Contact sc u) :
    (rack h.board).axes.length=h.front.desk.shelf.axes.length := by
  have part := ok.vault.grounded.part.length_eq
  rw [graph,PortController.fullLabels u ok.phase.even,List.length_range] at part
  obtain ⟨r,c⟩:=ok.vault.layout
  rw [List.length_append] at part
  have rows:=congrArg List.length r
  have cols:=congrArg List.length c
  simp only [dr,dc,Books.ds,List.length_map] at rows cols
  have keys : (reserve h.board).cs.length=h.ledger.cs.length := by
    rw [reserve];change (roster h.board).length=_
    rw [roster,List.length_reverse]
    exact ok.annotation.all.length_eq
  rw [PortCopyLedger.axes ok]
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append]
  omega

theorem axisBounds (ok : h.Contact sc u)
    (input : Prepared t u q₀ S v₀ s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (p : Placement t u h.board reg) (perm : L.Perm (h.board.X++h.board.Y)) :
    reg.V≤reg.X+physical u.n ∧ L.length≤physical u.n := by
  have hi:=input.loaded.stock.high
  rw [desk] at hi
  have active:=FiveScanCost.capacity ok.phase.base.armed.ready.table.sparse.1
    (show ∀i,i∈h.front.desk.shelf.axes →i∈List.range (physical u.n)
      from fun i l=>List.mem_range.mpr (hi i l))
  rw [List.length_range] at active
  have len:=p.limit
  rw [sizeEquiv ok] at len
  have nd:=perm.nodup_iff.mpr ok.exact.2.2.2.1
  obtain ⟨r,c⟩:=Seed.member ok
  have lim : PeelArray.bound (physical u.n) L := fun i l=>hi i
    (List.mem_append.mpr ((List.mem_append.mp (perm.subset l)).imp (fun a=>r a) (fun a=>c a)))
  have cap:=FiveScanCost.capacity (xs:=L) nd (show ∀i,i∈L→i∈List.range (physical u.n)
    from fun i l=>List.mem_range.mpr (lim i l))
  rw [List.length_range] at cap
  exact ⟨by omega,cap⟩

#print axioms sizeEquiv
#print axioms axisBounds
end Masks
end PortTwin
