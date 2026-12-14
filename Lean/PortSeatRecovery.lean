import PortSeatReceive
import PortPackShelf
/-! Read out the surviving hooks after completed physical axis compaction. -/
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
open PortChart.Replay (many manyRun)
variable {G : Nat} {way : Bool}
open PortGauge.Trim.Pack (Numbered)
variable {s₀ : FiveStore.Store F} {d₀ : PortPivot.Bid}
theorem rawBound (r : h.Restart sc u routes)
    (prior : PortGauge.Trim.Closed t u d₀ h p₀ routes x s₀) :
    ∀i∈(rack h.board).axes,i<physical u.n := by
  rw [←r.tour.toLayout.axes]
  exact prior.scene.size

theorem oldFit (r : h.Restart sc u routes)
    (prior : PortGauge.Trim.Closed t u d₀ h p₀ routes x s₀) :
    ∀k∈h.board.old,bud (reserve h.board) k<physical u.n := by
  intro k mk
  have a : k∈(reserve h.board).cs:=List.mem_reverse.mpr (List.mem_append_left _ mk)
  exact rawBound r prior _ (budAxis r.contact.vault a)

theorem assigned (r : h.Restart sc u routes) (legal : u.Legal)
    (prior : PortGauge.Trim.Closed t u d₀ h p₀ routes x s₀)
    (region : Fenced t u R h.board p₀) (ar : Arena t u R x)
    (old : Hooks x u.n R h.ledger routes) (m : Numbered t u p₀ x y h routes)
    (g : Near u.n R p₀)
    (a : Driven false y z (handle u.n R) p₀.B (oldBuds h)) :
    History z (physical u.n) (strips p₀.T (physical u.n)) (reserve h.board) routes p₀.B h.board.old := by
  have b:= (m.bands legal region ar).2.1
  have l:=g.low
  have q:=g.gap
  have k:=g.free
  have v:=g.endStrips
  have f:=g.endScratch
  have d:=g.aliasing
  have n:=hookBound (R:=R) (Nat.lt_of_lt_of_le (m.space legal prior r.present.even).legal.1
    (m.space legal prior r.present.even).legal.2)
  have t₁ : 49≤depot u.n R:=by unfold depot;omega
  apply rehydrate t₁ q (fun _ mk=>old.old r mk)
  · intro i hi
    have e:=a.hit i (by rw [oldBuds,List.length_map];exact hi)
    simp only [oldBuds,List.getElem_map,fromCell,toCell,Bool.false_eq_true,ite_false] at e
    have limit:=oldFit r prior _ (List.getElem_mem hi)
    unfold depot handle at n
    exact e.trans (b _ (by unfold handle;omega) (by unfold handle;omega))
  intro j t₂ c
  have keep : z.index j=y.index j := by
    apply a.keep _ (by omega)
    intro i hi
    change j≠p₀.B+7*i+1
    omega
  unfold depot at t₂ c
  exact keep.trans (b _ (by omega) (by omega))

theorem receiveRun (r : h.Restart sc u routes) (legal : u.Legal)
    (prior : PortGauge.Trim.Closed t u d₀ h p₀ routes x s₀)
    (region : Fenced t u R h.board p₀) (ar : Arena t u R x)
    (old : Hooks x u.n R h.ledger routes) (m : Numbered t u p₀ x y h routes)
    (wide : 128≤header t) :
    ∃z,Runs sc u (register t false) y z (registerFee u.n) ∧
      Shift y z (handle u.n R) (handle u.n R) p₀.B p₀.J ∧
      History z (physical u.n) (strips p₀.T (physical u.n)) (reserve h.board) routes p₀.B h.board.old := by
  have sp:=m.space legal prior r.present.even
  have near:=yards region wide (Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2)
  have mid:=region.place.middle
  have last:=region.place.last
  have endAt : p₀.B+7*(oldBuds h).length=p₀.J:=by rw [oldBuds,List.length_map,mid]
  have count:=prior.few
  rw [List.length_append] at count
  have bound : ∀d∈oldBuds h,d<physical u.n:=by
    intro d e
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp e
    exact oldFit r prior k mk
  obtain ⟨z,e,k⟩:=registerRun sc false sp (m.arena region ar) m.dim m.inner m.ctrl near endAt
    (by omega) (rawLabels m.stamps) bound (by simp) (by rw [oldBuds,List.length_map];omega)
  exact ⟨z,e,k.pull endAt,assigned r legal prior region ar old m near k⟩
#print axioms rawBound
#print axioms oldFit
#print axioms assigned
#print axioms receiveRun

end PortSeat
