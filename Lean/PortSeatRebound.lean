import PortSeatBankReady
/-! A complete Reopen physical pass, including outside memory and stable route pointers. -/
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
structure Rebound (t : Table) (u : Input F P) (R : Nat) (p : Region)
    (h : Harvest F P) (routes : Nat→List Nat) (x y : Ctrl F P) : Prop
    extends Seated t u R p h routes y where
  keep : ∀j, j<10 ∨ 48<j → outside u.n R j → j<extent t u ∨ PortFreshBank.base t u≤j →
    j<handle u.n R ∨ handle u.n R+physical u.n≤j →
    j<depot u.n R ∨ p.T≤j → j<p.B ∨ p.E≤j ∨ (j-p.B)%7≠1 → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def reboot (t : Table) := (register t false ;;ₚ rejoin t) ;;ₚ register t true
def rebootFee (n : Nat) := registerFee n+rejoinFee n+registerFee n

theorem rebootRun (r : h.Restart sc u routes) (legal : u.Legal)
    (prior : PortGauge.Trim.Closed t u d₀ h p₀ routes x s₀)
    (region : Fenced t u R h.board p₀) (ar : Arena t u R x)
    (old : Hooks x u.n R h.ledger routes) (m : Numbered t u p₀ x y h routes)
    (l : x.index (control t u.n+17)=p₀.A) (log : Logged h p₀.A x)
    (wide : 128≤header t) :
    ∃z,Runs sc u (reboot t) y z (rebootFee u.n) ∧ Rebound t u R p₀ h routes y z := by
  obtain ⟨v,p,a⟩:=recoverArchiveRun r legal prior region ar old m l log wide
  obtain ⟨w,q,b⟩:=rejoinRun r a.archive a.space a.arena a.inner wide a.raw a.prices a.signed
  have g:=yards region wide (Nat.lt_of_lt_of_le a.space.legal.1 a.space.legal.2)
  obtain ⟨z,j,c,d⟩:=publishHooksRun b r g legal region a.inner a.archive.ctrl a.archive.few
  refine ⟨z,(p.seq q).seq j,⟨c,?_,d.field.trans (b.field.trans a.field),
    d.val.trans (b.val.trans a.val),d.res.trans (b.res.trans a.res)⟩⟩
  intro i b₁ b₂ b₃ b₄ b₅ b₆
  have l:=region.place.last
  rw [d.same _ (by omega) b₄,b.keep _ b₁ b₂ b₃ b₅ b₆,a.keep _ (by omega) (by omega) (by omega)]

theorem Rebound.stable (v : Rebound t u R p₀ h routes y z)
    (g : Near u.n R p₀) (j : Nat) (l : p₀.T≤j)
    (c : j<p₀.B ∨ p₀.E≤j ∨ (j-p₀.B)%7≠1) : z.index j=y.index j := by
  have pos:=Nat.lt_of_lt_of_le v.plan.space.legal.1 v.plan.space.legal.2
  have low:=g.low
  have e:=g.free
  have a:=hookBound (R:=R) pos
  have b:=g.gap
  have d:=g.endStrips
  have f:=g.endScratch
  have q:=v.plan.arena.above
  unfold PortFreshBank.top at q
  unfold depot at a b
  exact v.keep _ (by omega) (by unfold outside mark PortRole.bank;omega) (by omega)
    (by omega) (by omega) c

theorem Rebound.early (v : Rebound t u R p₀ h routes y z)
    (g : Near u.n R p₀) (j : Nat) (a : j<10∨48<j) (b : j<R)
    (c : j<extent t u ∨ PortFreshBank.base t u≤j) :
    z.index j=y.index j := by
  have e:=g.free
  have k:=g.aliasing
  have l:=g.endStrips
  have i:=g.endScratch
  have d:=g.gap
  unfold depot at d
  exact v.keep _ a (by unfold outside mark PortRole.bank;omega) c (by unfold handle;omega)
    (by unfold depot;omega) (by omega)

theorem Rebound.live (v : Rebound t u R p₀ h routes y z)
    (g : Near u.n R p₀) (h₀ : PortClip.Live t u s₀ y) (f : Fenced t u R h.board p₀) :
    PortClip.Live t u s₀ z := by
  have bot:=StencilPivotWindow.bounds h₀
  change header t+8≤PortGauge.Deck.key t u.n ∧ PortGauge.Deck.key t u.n≤y.index (header t+1) at bot
  have above:=v.plan.arena.above
  have high:=v.plan.arena.safe
  have old:=PortFreshBank.before t u
  have ar : PortGauge.Deck.key t u.n+2=archive t u.n:=(PortScanArena.below t u).2.2.1
  have low : 5<extent t u:=by unfold extent positions queueBase flags archive;omega
  have ceil : archive t u.n<extent t u:=by unfold extent positions queueBase flags;omega
  have upper:=f.upper
  have top:=f.place.endBound
  have last:=f.place.axes
  have peak:=f.bands.1
  have sep:=f.place.maps
  have m₀:=f.place.endAt
  unfold PortFreshBank.top at above
  rw [v.early g _ (by omega) (by omega) (by omega)] at high
  refine StencilPivotWindow.keep h₀ ?_ (fun i _=>congrFun v.field i)
  intro j e
  change j<7∨j=9∨header t≤j∧j<PortGauge.Deck.key t u.n∨y.index (header t+1)≤j at e
  by_cases large : y.index (header t+1)≤j
  · exact v.stable g _ (by omega) (by omega)
  exact v.early g _ (by omega) (by omega) (by omega)
#print axioms rebootRun
#print axioms Rebound.stable
#print axioms Rebound.early
#print axioms Rebound.live

end PortSeat
