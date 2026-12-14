import PortSeatRestocked
import PortChartGaugeFileRoutes
/-! Successor-PC transport for the repaired files and explicit quadratic tariff. -/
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
theorem Restocked.next (m : Restocked sc t u d₀ R h p₀ routes storage x y)
    (pc : Nat) : Restocked sc t u d₀ R h p₀ routes storage x (jump y pc) := by
  obtain ⟨z,e,s⟩:=m.journey
  have b:=m.banks
  exact ⟨⟨z,e,⟨s.keep,s.field,s.val,s.res⟩⟩,m.current.jump pc,⟨m.locator.route,m.locator.support⟩,
    ⟨m.locked.content,m.locked.holds⟩,m.signed,rawMove m.raw (fun _ _ _=>rfl),
    ⟨b.tracked.move (fun _ _=>rfl) (fun _ _=>rfl),b.manifest.move (fun _ _ _=>rfl),b.room⟩,
    m.empty⟩

theorem Restocked.renewed (m : Restocked sc t u d₀ R h p₀ routes storage x y) :
    PortChart.Exit.Compact.Renewed sc u h routes storage := by
  obtain ⟨z,e,_⟩:=m.journey
  obtain ⟨_,f,_⟩:=e.trace
  exact f.renewed

theorem Restocked.allocation (m : Restocked sc t u d₀ R h p₀ routes storage x y) :
    x.index (header t+1)+physical u.n*physical u.n≤y.index (header t+1) := by
  obtain ⟨_,e,s⟩:=m.journey
  obtain ⟨z,f,k⟩:=e.trace
  have l:=PortFreshBank.before t u
  have p:=m.current.plan.arena.above
  have d:=m.current.bank.space.upper
  have q:=m.current.bank.space.nonzero
  have a:=StencilPivotWindow.ceiling t
  have o : header t+1<extent t u:=by unfold extent positions queueBase flags archive;omega
  unfold PortFreshBank.top PortFreshBank.base at p
  have b:=f.rank.above
  have c:=m.current.plan.arena.safe
  have stamp:=s.low m.current.bank.space (header t+1) (by omega) (by omega)
  have low : header t+1<depot u.n R:=by unfold depot;omega
  have high : header t+1<p₀.B:=by
    have first:=m.current.bank.space.nonzero
    obtain ⟨_,_,old,_⟩:=f.numbered
    have g:=old.closed.last.place
    have h:=g.lower
    have v:=g.maps
    rw [PortGauge.Reroll.controlEq] at h
    omega
  rw [stamp,k.keep _ (by omega) (by unfold outside mark PortRole.bank;omega)
    (.inl o) (by unfold handle;omega) (.inl low) (.inl high)]
  exact f.growth

open PortGauge.Trim.Yard.Files (fetchFee setupFee startFee loopFee)
open PortGauge.Trim.Yard.Files.Repair (commitFee primeFee warmFee)

theorem fileCost (pos : 0<n) :
    fileFee n≤6800*(physical n*(physical n*width n)) := by
  have a : 64≤physical n:=by unfold physical;omega
  have b:=Nat.mul_le_mul_right (physical n) a
  have c:=Nat.mul_le_mul_left (physical n) (Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos pos))
  have d:=rebootCost pos
  unfold fileFee renewFee PortGauge.Trim.Yard.Files.fee startFee fetchFee setupFee loopFee
    commitFee primeFee warmFee vaultFee PortGauge.Reroll.seekFee
  simp only [Nat.mul_add]
  rw [Nat.mul_left_comm (physical n) 24,Nat.mul_left_comm (physical n) 4]
  omega
#print axioms Restocked.next
#print axioms Restocked.renewed
#print axioms Restocked.allocation
#print axioms fileCost

end PortSeat
