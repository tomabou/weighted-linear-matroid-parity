import PortSeatRepair
/-! Actual cut ledger after reentry: stable compact routes, authorities, prices, and the original row and column order. -/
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
variable {storage : Nat→Nat→List Nat}
open PortGauge.Trim.Pack (Finished)
open PortBatchArchive (Banks)
open PortGauge.Trim.Yard.Files (rank)
open PortGauge.Trim.Yard.Files.Repair (Ready Bounded Safe renew renewRun renewFee)
structure Restocked (sc : Scalars P) (t : Table) (u : Input F P) (q : PortPivot.Bid)
    (R : Nat) (h : Harvest F P) (p : Region) (routes : Nat→List Nat)
    (storage : Nat→Nat→List Nat) (x y : Ctrl F P) : Prop where
  journey : ∃z,Recruited sc t u q R h p routes storage x z ∧
    Safe z y R (vault u.n R) (physical u.n)
  current : files t u R h routes y
  locator : Locator y u.n R
  locked : Locked y u.n R (goods u h) (routed (span u) h routes)
  signed : Signed u.n R y (compact u h routes).desk (goods u h)
  raw : Raw y p.X (compact u h routes).desk.shelf.axes
  banks : Banks t u q (initialLabels u h.board.B') y
  empty : y.result=[]

theorem Recruited.stock (e : Recruited sc t u d₀ R h p₀ routes storage x z)
    (legal : u.Legal) (r : h.Restart sc u routes)
    (region : Fenced t u R h.board p₀) (wide : 128≤header t)
    (loc : Locator x u.n R) (frame : Safe z y R (vault u.n R) (physical u.n))
    (file : files t u R h routes y) :
    Restocked sc t u d₀ R h p₀ routes storage x y := by
  have p:=e.view legal region wide
  have pos:=Nat.lt_of_lt_of_le file.plan.space.legal.1 file.plan.space.legal.2
  have g:=yards region wide pos
  have info:=file.bank.space
  have base:=info.upper
  have low:=g.low
  have aux:=frame.auxiliary info
  have depotHigh : ∀i,depot u.n R≤i→y.index i=z.index i:=
    fun i l=>frame.high info i l
  have fresh:=e.locator loc g
  have va:=(PortChart.Exit.Compact.ready r).force
  have bound:=p.seated.plan.bound
  have cap:=file.plan.arena.above
  have old:=PortFreshBank.before t u
  have ar : PortGauge.Deck.key t u.n+2=archive t u.n:=(PortScanArena.below t u).2.2.1
  have ceil:=g.gap
  have d:=g.endStrips
  have v:=g.endScratch
  have m:=g.aliasing
  have a:=region.place.endAt
  have b:=region.place.axes
  have dim:=info.nonzero
  have guard : PortFreshBank.base t u≤R:=by unfold PortFreshBank.top at cap;omega
  refine ⟨⟨z,e,frame⟩,file,fresh.transport (fun i l m=>aux _ l (by unfold handle at m;omega)),
    p.locked.transfer (fun _ mk=>bound _ (budAxis va mk))
      (fun i l m=>aux _ (by unfold handle at l;omega) (by unfold handle at m;omega))
      (fun i l _=>depotHigh _ l),?_,rawMove p.raw (fun i l _=>depotHigh i (by omega)),?_,
    frame.res.trans p.empty⟩
  · intro i hi
    have fit:=bound i hi
    have f₁ : PortLaunch.Records.ptr (PortShadow.base u.n R) i+1<vault u.n R:=by
      unfold PortLaunch.Records.ptr PortShadow.base;omega
    rw [PortDeadlineMerge.key,frame.val _ (.inl (by omega)),frame.val _ (.inl f₁)]
    exact p.seated.signed i hi
  apply PortGauge.Polish.bankMove p.banks
  · intro i l b _
    unfold PortFreshBank.base at guard
    exact frame.low info i (by omega) (by omega)
  rw [frame.low info _ (by omega) (by omega)]
  exact Nat.le_refl _

def fileRun (t : Table) := reboot t ;;ₚ renew t
def fileFee (n : Nat) := rebootFee n+renewFee n

theorem restockRun (r : h.Restart sc u routes) (legal : u.Legal)
    (region : Fenced t u R h.board p₀) (wide : 128≤header t)
    (old : Hooks x u.n R h.ledger routes) (loc : Locator x u.n R)
    (small : ∀i∈h.front.desk.shelf.axes,i<physical u.n)
    (f : Finished sc t u d₀ R h p₀ routes storage x y) :
    ∃z,Runs sc u (fileRun t) y z (fileFee u.n) ∧
      Restocked sc t u d₀ R h p₀ routes storage x z := by
  obtain ⟨v,a,m⟩:=recruitRun r legal region wide old small f
  obtain ⟨z,b,q,j⟩:=(m.view legal region wide).renew r region
  exact ⟨z,a.seq b,m.stock legal r region wide loc q j⟩
#print axioms Recruited.stock
#print axioms restockRun

end PortSeat
