import PortSeatDurable
import PortShadowClock
import PortAliasStart
/-! Derive the compact active-label bounds, owner ranges and split coordinates from the actual post-augmentation chamber. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)
open PortGauge.Trim.Yard (Fenced vault)
open PortGauge.Trim.Pack (Seal)
open PortGauge.Trim.Yard (vaultFee locate locateRun)
open FiveBound (width)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open PortChart.Exit.Compact (axis cut accounts routed chart Indexed)
open PortController (span)
open PortRefresh (Plan Prices)
open PortShadow (Signed)

abbrev compact (u : Input F P) (h : Harvest F P) (routes : Nat→List Nat) :=
  PortChart.Exit.Compact.next u h routes

abbrev goods (u : Input F P) (h : Harvest F P) := accounts (span u) (reserve h.board)

abbrev stageArchive (t : Table) (u : Input F P) (R : Nat) (h : Harvest F P)
    (p : Region) (routes : Nat→List Nat) (x : Ctrl F P) :=
  Archive t u R h p (axis (span u) (reserve h.board)) (cut (reserve h.board)) routes x

theorem rankReady (r : h.Restart sc u routes) (d : stageArchive t u R h p₀ routes x)
    (sp : Space t u x) (ar : Arena t u R x) 
    (names : Raw x p₀.X (compact u h routes).desk.shelf.axes) :
    Rank t u p₀ x (compact u h routes).desk.shelf ∧
      ∀k∈(goods u h).cs,grand u+k<physical u.n := by
  have pack : Indexed (span u) (post h routes) (reserve h.board):=
    Indexed.station r.present.base r.present.even
  have fits : ∀i∈(post h routes).axes,i<physical u.n:=by rw [r.tour.toLayout.axes];exact d.bound
  have total:=pack.limit fits
  have dense:=pack.dense
  have compacted:=pack.compressed
  have here : 2*grand u=span u := PortController.totalColumns u r.present.even
  unfold PortChart.Exit.Compact.capacity at total
  let a:=axis (span u) (reserve h.board)
  let g:=chart a (post h routes)
  have rows : g.rows.length=(rack h.board).rows.length:=by
    rw [show g.rows=(post h routes).rows.map a.put from pack.preserves.rows,List.length_map]
    rw [Shelf.rows,r.tour.realB,r.tour.spareD];rfl
  have cols : g.cols.length=(rack h.board).cols.length:=by
    rw [show g.cols=(post h routes).cols.map a.put from pack.preserves.cols,List.length_map]
    rw [Shelf.cols,r.tour.realN,r.tour.spareE];rfl
  have lo:=ar.above
  have order:=PortScanArena.order t u
  have high:=d.fence.fixed
  have more:=d.fence.place.maps
  have seq:=d.fence.place.endAt
  have after₁:=d.fence.place.axes
  refine ⟨⟨sp.toLayout,d.dim,d.ctrl,by omega,?_,?_,names,?_,compacted.disjoint⟩,?_⟩
  · change p₀.Y=p₀.X+g.rows.length
    rw [rows,d.fence.place.split]
  · change p₀.V=p₀.Y+g.cols.length
    rw [cols,d.fence.place.close]
  · intro i m
    have small:=List.mem_range.mp (dense.1.mem_iff.mp m)
    unfold PortChart.Exit.Compact.capacity at small
    omega
  intro k m
  have lt:=List.mem_range.mp (dense.2 ▸ (show k∈(ledger a (cut (reserve h.board)) (reserve h.board)).cs from m))
  omega
#print axioms rankReady

end PortSeat
