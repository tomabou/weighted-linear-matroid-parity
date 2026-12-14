import PortSeatInstall
import PortChartGaugeFileReady
/-! Synchronisation with the concrete cap-card repair on a finished restart. -/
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
abbrev files (t : Table) (u : Input F P) (R : Nat) (h : Harvest F P)
    (routes : Nat→List Nat) (y : Ctrl F P) :=
  Ready t u R y (FiveStore.initial (compact u h routes).desk.shelf.M)
    (packed u h routes) (goods u h) (compact u h routes).desk (compact u h routes).mark
    (rank (goods u h)) (cut (reserve h.board)).get

theorem Recruited.locator (c : Recruited sc t u d₀ R h p₀ routes storage x z)
    (a : Locator x u.n R) (g : Near u.n R p₀) : Locator z u.n R := by
  obtain ⟨y,f,r⟩:=c.trace
  have pos:=Nat.lt_of_lt_of_le f.space.legal.1 f.space.legal.2
  have at₀:=g.low
  have bound:=hookBound (R:=R) pos
  have lo:=g.free
  have hi:=g.gap
  have m:=g.endStrips
  have p:=g.endScratch
  have q:=g.aliasing
  have b:=f.arena.above
  unfold PortFreshBank.top at b
  unfold handle depot at bound
  unfold depot at hi
  apply a.transport
  intro i l e
  unfold table at l
  unfold handle at e
  exact (r.keep _ (by omega) (by unfold outside mark PortRole.bank;omega) (by omega)
    (by unfold handle;omega) (by unfold depot;omega) (by omega)).trans
      (f.vault i (by omega) (by omega))

theorem Outpost.tagged (p : Outpost t u d₀ R h p₀ routes z) (r : h.Restart sc u routes) :
    Bounded (physical u.n) (compact u h routes).mark := by
  intro i _ j m
  exact p.seated.plan.bound _ (((PortChart.Exit.Compact.ready r).present.base.escrow.marks i j m).1)

theorem Outpost.links (p : Outpost t u d₀ R h p₀ routes z) (r : h.Restart sc u routes) :
    ∀k∈(reserve h.board).cs,
      ((goods u h).link ((cut (reserve h.board)).put k)).1<physical u.n ∧
      ((goods u h).link ((cut (reserve h.board)).put k)).2<physical u.n := by
  intro k m
  have mk : (cut (reserve h.board)).put k ∈ (goods u h).cs:=List.mem_map_of_mem m
  have eq:=endsOf (PortChart.Exit.Compact.ready r).force mk
  exact ⟨p.seated.plan.bound _ (List.mem_append_left _ (List.mem_append_right _ eq.1)),
    p.seated.plan.bound _ (List.mem_append_right _ (List.mem_append_right _ eq.2))⟩

theorem Outpost.renew (p : Outpost t u d₀ R h p₀ routes z) (r : h.Restart sc u routes)
    (f : Fenced t u R h.board p₀) :
    ∃y,Runs sc u (renew t) z y (renewFee u.n) ∧ Safe z y R (vault u.n R) (physical u.n) ∧
      files t u R h routes y := by
  have num : (reserve h.board).cs.reverse.length=(h.board.old++h.board.new).length := by
    change (h.board.old++h.board.new).reverse.reverse.length=_
    rw [List.reverse_reverse]
  have size : (goods u h).cs.length=(h.board.old++h.board.new).length := by
    unfold goods accounts;rw [ledgerSize]
  have s:=p.few
  exact renewRun sc p.seated.plan p.live p.seated.tags (p.tagged r) p.ctrl f p.stamps num
    (by omega) ((List.reverse_perm _).nodup_iff.mpr r.contact.vault.unique) (p.links r)
#print axioms Recruited.locator
#print axioms Outpost.tagged
#print axioms Outpost.links
#print axioms Outpost.renew

end PortSeat
