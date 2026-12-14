import PortMaskStage
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Interface with the physical walk selector. Neither selected masks
nor their populations are part of the old card storage. -/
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

structure Seat (t : Table) (u : Input F P) (h : Harvest F P) (x : Ctrl F P) : Prop where
  layout : PortRoster.Layout t u x
  support : Support (physical u.n) (extent t u) h.front.desk.shelf.axes x
  bound : PeelArray.bound (physical u.n) (h.board.X++h.board.Y)
  rows : ∀i<physical u.n,x.index (extent t u+i)=3 ↔ i∈h.board.X
  cols : ∀i<physical u.n,x.index (extent t u+i)=4 ↔ i∈h.board.Y
  hm : 0<u.m
  le : u.m≤u.n

theorem Seat.actual (ok : h.Contact sc u) (input : Prepared t u q₀ S v₀ s x r₀ q pool e)
    (desk : q.desk=h.front.desk) (sel : Shows (physical u.n) r₀ true h.board.X h.board.Y) :
    Seat t u h x := by
  have hi := input.loaded.stock.high
  rw [desk] at hi
  have axis := Seed.member ok
  have all := input.resident.all
  rw [desk] at all
  have d:=input.resident.data
  obtain ⟨hm,le⟩:=input.loaded.space.legal
  refine ⟨input.resident.layout,active input.resident.buffer.live.factors.dim d all hi,
    ?_,?_,?_,hm,le⟩
  · exact fun i z=>hi i (List.mem_append.mpr ((List.mem_append.mp z).imp
      (fun l=>axis.1 l) (fun l=>axis.2 l)))
  · intro i l
    rw [d i l,(slot _).1,sel.rows i l]
  intro i l
  rw [d i l,(slot _).2,sel.cols i l]

abbrev Started (t : Table) (u : Input F P) (h : Harvest F P) (reg : PortGauge.Trim.Region)
    (x : Ctrl F P) :=
  House (physical u.n) reg.M reg.T (extent t u) h.front.desk.vacant h.ledger
    h.board.X h.board.Y x

abbrev Inputs (u : Input F P) (h : Harvest F P) (reg : PortGauge.Trim.Region)
    (x : Ctrl F P) :=
  drafts (physical u.n) h.front.desk.vacant h.ledger x reg.B reg.R (h.board.old++h.board.new)

theorem Geometry.house (v : Geometry t u h reg x) (ok : h.Contact sc u) (r : Seat t u h x)
    (g : Temp (physical u.n) reg.T (control t u.n) reg.E x y)
    (m : Target (physical u.n) reg.M reg.T h.front.desk.vacant h.ledger y) :
    Started t u h reg y ∧ Inputs u h reg y := by
  obtain ⟨lo,mid,hi⟩:=orderSize r.hm r.le t
  have a:=v.place.order
  have e : reg.M=scratch t u:=v.place.mask
  have endAt:=v.place.endAt
  have h₁:=v.place.fit
  have h₂:=v.sep
  have b:=PortGauge.Reroll.controlFloor t u.n
  have f : Raw (physical u.n) reg.T h.front.desk.vacant h.ledger y :=
    v.links.keep (fun i l o=>g.keep _ (by omega) (by omega) (by omega) (by omega))
  have slots (i : Nat) (l : i<physical u.n) :=
    g.keep (extent t u+i) (by omega) (by omega) (by omega) (by omega)
  exact ⟨⟨by omega,by omega,by omega,f,m,
    fun i l=>by rw [slots i l,r.rows i l],fun i l=>by rw [slots i l,r.cols i l],
    ok.exact.2.2.2.1,r.bound,(g.keep _ (by decide) (by omega) (by omega) (by omega)).trans r.support.dim⟩,
    v.masks.keep (fun i l u=>g.keep _ (by omega) (by omega) (by omega) (by omega))
      (fun i l u=>g.keep _ (by omega) (by omega) (by omega) (by omega))⟩

#print axioms Seat.actual
#print axioms Geometry.house
end Masks
end PortTwin
