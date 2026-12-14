import PortSeatFit
/-! Full chronological replay, persistent stripe export and concrete role/roster recovery at the compact re-entry panel. -/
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

abbrev packed (u : Input F P) (h : Harvest F P) (routes : Nat→List Nat) :=
  PortRoster.initial (compact u h routes).desk.shelf.rows (compact u h routes).desk.shelf.cols

structure Returned (t : Table) (u : Input F P) (R : Nat) (p : Region) (h : Harvest F P)
    (routes : Nat→List Nat) (x y : Ctrl F P) : Prop where
  keep : ∀j, j<10 ∨ 48<j → outside u.n R j → j<extent t u ∨ PortFreshBank.base t u≤j →
    j<depot u.n R ∨ p.T≤j → j<p.B ∨ p.E≤j ∨ (j-p.B)%7≠1 → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  plan : Plan t u R y (packed u h routes) (compact u h routes).desk
  tags : Tagged (mark u.n R) (physical u.n) y (compact u h routes).mark
  signed : Signed u.n R y (compact u h routes).desk (goods u h)
  pointer : LinkedStripes y (physical u.n) (depot u.n R) p.B (goods u h).cs.length
  faces : Faces u.n R y (goods u h) (routed (span u) h routes) p.B (goods u h).cs.reverse

def rejoin (t : Table) := migrate t ;;ₚ program t

def rejoinFee (n : Nat) := migrateFee n+fee (physical n)

theorem rejoinRun (r : h.Restart sc u routes) (d : stageArchive t u R h p₀ routes x)
    (sp : Space t u x) (ar : Arena t u R x) (inner : x.index 5=width u.n)
    (wide : 128≤header t) (names : Raw x p₀.X (compact u h routes).desk.shelf.axes)
    (prices : Prices t u x (compact u h routes).desk)
    (signed : Signed u.n R x (compact u h routes).desk (goods u h)) :
    ∃y,Runs sc u (rejoin t) x y (rejoinFee u.n) ∧ Returned t u R p₀ h routes x y := by
  have pos:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have p:=yards d.fence wide pos
  obtain ⟨e,rank⟩:=rankReady r d sp ar names
  obtain ⟨z,a,f⟩:=d.migrateRun sp ar inner sc wide r.contact.vault
  have q:=p.aliasing
  have g:=p.afterCards
  have fixed:=d.fence.fixed
  have endDeck:=d.fence.place.endAt
  have lo : R≤depot u.n R:=by have:=p.free;unfold depot;omega
  have first : R≤p₀.B:=by omega
  obtain ⟨s,b⟩:=f.space lo first ar sp
  have m:=f.liftRank lo first d.fence.low e ar sp (by omega) g
  have size : p₀.E=p₀.B+7*(goods u h).cs.length:=by
    unfold goods accounts;rw [ledgerSize,endDeck]
  have cost : Prices t u z (compact u h routes).desk:=by
    intro i l;rw [PortDeadlineMerge.key,f.val];exact prices _ l
  have v:=PortChart.Exit.Compact.ready r
  obtain ⟨y,c,w₁,plan,tag⟩:=run sc m s b wide d.fence.low v.force rank f.faces size
    h.front.desk.s.origin cost
  have last:=w₁.late b p.low
  refine ⟨y,a.seq c,⟨?_,w₁.field.trans f.field,w₁.val.trans f.val,w₁.res.trans f.res,
    plan,tag,?_,?_,f.faces.move last⟩⟩
  · intro j l l₁ l₂ l₃ l₄
    rw [w₁.ix _ l l₁ l₂,f.keep _ (by omega) l₃ l₄]
  · intro i m₀
    rw [PortDeadlineMerge.key,w₁.val,f.val]
    exact signed _ m₀
  intro i l
  rw [last _ (by omega)]
  exact f.pointer i l
#print axioms rejoinRun

end PortSeat
