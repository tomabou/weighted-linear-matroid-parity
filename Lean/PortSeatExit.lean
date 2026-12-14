import PortSeatEnd
/-! Reentry projections for the actual matrix, signed scores, card data, and tight cost. -/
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
theorem rebootCost (pos : 0<n) :
    rebootFee n≤4100*(physical n*(physical n*width n)) := by
  have a : 64≤physical n:=by unfold physical;omega
  have b:=Nat.mul_le_mul_right (physical n) a
  have c:=Nat.mul_le_mul_left (physical n) (Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos pos))
  unfold rebootFee registerFee rejoinFee migrateFee generateFee fee vaultFee
  simp only [Nat.mul_add,Nat.mul_comm (physical n) 4,Nat.mul_comm (physical n) 41,
    Nat.mul_comm (physical n) 11,Nat.mul_comm (physical n) 24,Nat.mul_comm (physical n) 118,
    Nat.mul_comm (physical n) 26,Nat.mul_assoc]
  rw [Nat.mul_left_comm (physical n) 4,Nat.mul_left_comm (physical n) 41,Nat.mul_left_comm (physical n) 11]
  omega

structure Outpost (t : Table) (u : Input F P) (q : PortPivot.Bid) (R : Nat)
    (h : Harvest F P) (p : Region) (routes : Nat→List Nat) (z : Ctrl F P) : Prop where
  seated : Seated t u R p h routes z
  locked : Locked z u.n R (goods u h) (routed (span u) h routes)
  live : PortClip.Live t u (FiveStore.initial (compact u h routes).desk.shelf.M) z
  banks : Banks t u q (initialLabels u h.board.B') z
  empty : z.result=[]
  raw : Raw z p.X (compact u h routes).desk.shelf.axes
  stamps : Stamped z (physical u.n) (reserve h.board)
    (axis (span u) (reserve h.board)) (cut (reserve h.board)) p.B (p.X+physical u.n)
    p.R (reserve h.board).cs.reverse
  ctrl : PortGauge.Trim.Words z (control t u.n) p
  marker : z.index (control t u.n+17)=p.A
  finish : p.E=p.B+7*(goods u h).cs.length
  few : 2*(goods u h).cs.length≤physical u.n

theorem Recruited.view (e : Recruited sc t u d₀ R h p₀ routes storage x z)
    (legal : u.Legal) (region : Fenced t u R h.board p₀) (wide : 128≤header t) :
    Outpost t u d₀ R h p₀ routes z := by
  obtain ⟨y,f,a⟩:=e.trace
  obtain ⟨w,s,d,m,_⟩:=f.numbered
  have pos:=Nat.lt_of_lt_of_le f.space.legal.1 f.space.legal.2
  have g:=yards region wide pos
  have low:=g.low
  have fixed:=region.fixed
  have bot:=f.arena.above
  have near:=PortFreshBank.before t u
  have order:=PortScanArena.below t u
  have archiveEq : PortGauge.Deck.key t u.n+2=archive t u.n:=order.2.2.1
  have early : 48<extent t u:=by unfold extent positions queueBase flags archive;omega
  have before : header t+1<extent t u:=by unfold extent positions queueBase flags archive;omega
  have afterE:=g.afterCards
  have afterR:=g.afterRaw
  have bl:=g.aliasing
  have finish:=f.finish
  have endAt:=region.place.endAt
  have l:=controlFloor t u.n
  have o:=region.low
  have c : PortFreshBank.base t u≤control t u.n:=(PortGauge.Reroll.orderBound legal t).2.2
  have pp : 0<physical u.n:=by unfold physical;omega
  have small:=d.closed.few
  have shift:=f.growth
  have big:=g.free
  have keep17 : z.index (control t u.n+17)=y.index (control t u.n+17):=
    a.keep _ (by omega) (by unfold outside mark PortRole.bank;omega) (by omega)
      (by unfold handle;omega) (by unfold depot;omega) (by omega)
  unfold PortFreshBank.top at bot
  refine ⟨a.toSeated,e.locked,a.live g m.live region,?_,a.res.trans f.empty,
    rawMove m.raw (fun j b _=>a.stable g j (by omega) (by omega)),?_,
    PortGauge.Trim.held m.ctrl (fun _ i b=>a.early g _ (by omega) (by omega) (by omega)),
    keep17.trans f.marker,finish,?_⟩
  · apply PortGauge.Polish.bankMove f.banks
    · intro i v b _
      have c' : i<PortFreshBank.base t u:=by unfold PortFreshBank.base;omega
      exact a.early g _ (by omega) (by omega) (.inl b)
    rw [a.early g _ (by omega) (by omega) (by omega)]
    exact Nat.le_refl _
  · exact reread m.stamps (by omega) (by omega) (by omega)
      (fun _ l m=>a.stable g _ (by omega) (by omega))
      (fun _ l=>a.stable g _ (by omega) (by omega))
      (fun _ l=>a.stable g _ (by omega) (by omega)) a.val
  unfold goods accounts
  rw [ledgerSize]
  exact small
#print axioms rebootCost
#print axioms Recruited.view

end PortSeat
