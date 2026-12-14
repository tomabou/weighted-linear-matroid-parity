import PortDeepLoad
import PortChartGaugeRisePark
namespace PortDeep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)
open PortGauge.Trim.Yard.Files.Repair (Registry Root readCmd readRun readFee)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files (priceAt)
open FiveStore (Store)
variable {b : Desk F P} {labels : Nat→Option Nat} {rr : PortRoster.Roster}
  {book : Books P} {num past : Nat→Nat} {st : Store F}

structure Frame (x y : Ctrl F P) (R n : Nat) : Prop where
  ix : ∀i,i<10 ∨ 48<i → y.index i=x.index i
  field : y.field=x.field
  res : y.result=x.result
  val : ∀i,i<12 ∨ 14≤i → i<base (vault n R) (physical n) ∨
      base (vault n R) (physical n)+2*physical n≤i → y.value i=x.value i

theorem Frame.ready [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] (f : Frame x y R u.n)
    (a : Ready t u R x st rr book b labels num past) (wide : 128≤header t) :
    Ready t u R y st rr book b labels num past := by
  have r:=(PortRole.space a.plan.arena wide).2.2
  have gap:=a.bank.space.upper
  have pos:=a.bank.space.nonzero
  have plan : PortRefresh.Plan t u R y rr b := by
    have h:=PortScanArena.order t u
    have m:=PortScanArena.below t u
    have l:=a.plan.arena.above
    refine a.plan.relocated (fun i e=>f.ix _ (by omega)) ?_
    intro i mi
    have bound:=a.plan.bound i mi
    rw [←a.plan.prices _ mi]
    unfold key
    rw [f.val _ (by unfold ptr;omega) (by unfold ptr base;omega),
      f.val _ (by unfold ptr;omega) (by unfold ptr base;omega)]
  have live : PortClip.Live t u st y := by
    refine StencilPivotWindow.keep a.live ?_ (fun i _=>congrFun f.field i)
    intro i e
    have hi := a.plan.arena.safe
    have := PortScanArena.band u.n R
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<PortGauge.Deck.key t u.n ∨ x.index (header t+1)≤i at e
    exact f.ix _ (by omega)
  have tags : Tagged (mark u.n R) (physical u.n) y labels :=
    fun i hi => (f.ix _ (by unfold PortArm.Donor.bank mark;omega)).trans (a.tags i hi)
  refine a.updated (fun i e=>f.ix i (by unfold PortStrips.InPark at e;omega))
    plan live tags ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩ ?_
  intro i mi
  obtain ⟨l,m,_⟩:=a.bank.interval mi
  have saved:=a.bank.data i mi
  rw [←saved.fee,PortGauge.Deck.value,PortGauge.Deck.value,
    f.val _ (by omega) (by unfold base;omega),f.val _ (by omega) (by unfold base;omega)]

theorem Frame.signed (f : Frame x y R u.n)
    (a : Ready t u R x st rr book b labels num past) (wide : 128≤header t)
    (old : PortShadow.Signed u.n R x b book) :
    PortShadow.Signed u.n R y b book := by
  have r:=(PortRole.space a.plan.arena wide).2.2
  have gap:=a.bank.space.upper
  intro i hi
  have bound:=a.plan.bound i hi
  rw [←old _ hi]
  unfold key
  rw [f.val _ (by unfold ptr PortShadow.base;omega) (by unfold ptr PortShadow.base base;omega),
    f.val _ (by unfold ptr PortShadow.base;omega) (by unfold ptr PortShadow.base base;omega)]

theorem Frame.date (f : Frame x y R u.n) (a : Ready t u R x st rr book b labels num past) :
    key y 10=key x 10 := by
  have gap:=a.bank.space.upper
  have pos:=a.bank.space.nonzero
  unfold key
  rw [f.val _ (by omega) (by unfold base;omega),f.val _ (by omega) (by unfold base;omega)]

#print axioms Frame.ready
#print axioms Frame.signed
#print axioms Frame.date

end PortDeep
