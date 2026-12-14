import PortDeepSeed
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
open PortEpoch.Later (Live Toll)
open PortChart.Exit.SignedSweep (Pulse Flags)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {e₁ : Store F} {X₁ : PortPrefix.Book F P} {g₁ : Live t sc u X₁ x}

def priced (b : Desk F P) (w : Books P) : Desk F P :=
  {b with s:={b.s with g:={b.s.g with h:=H w}}}

def Spill (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) :=
  Copied x y (base (vault u.n R) (physical u.n)) (queueBase t u) (physical u.n)

theorem spillRun (sc : Scalars P) (p : Ready t u R x st rr book b labels num past)
    (wide : 128≤header t) : ∃y,Runs sc u (transfer t true) x y (488*physical u.n+75) ∧
    Spill t u R x y := transferRun sc p wide true

theorem Spill.ready (f : Spill t u R x y)
    (a : Ready t u R x st rr book b labels num past) (wide : 128≤header t)
    (old : Exact u.n R x b book) :
    Ready t u R y st rr book (priced b book) labels num past := by
  unfold Spill at f
  have r:=(PortRole.space a.plan.arena wide).2.2
  have gap:=a.bank.space.upper
  have pos:=a.bank.space.nonzero
  have h:=PortScanArena.order t u
  have m:=PortScanArena.below t u
  have l:=a.plan.arena.above
  have plan : PortRefresh.Plan t u R y rr (priced b book) := by
    have g : PortRefresh.Resident t u R x y:=fun i e=>f.ix _ (by omega)
    have m₁:=g.metadata a.plan.arena a.plan.space
    have dir := a.plan.dir.copy (y:=y) (fun i lo hi=>g _ (by
      unfold PortArm.limit PortScanArena.mark at *;omega))
    refine ⟨m₁.1,m₁.2,(g 1 (.inl rfl)).trans a.plan.size,?_,?_,a.plan.sides,
      a.plan.clear,a.plan.bound,?_,?_⟩
    · exact ⟨dir.slots,dir.links.prev,dir.links.gate,dir.links.name⟩
    · intro i hi
      change i<physical u.n at hi
      exact (f.ix _ (by omega)).trans (a.plan.encoded _ hi)
    · exact a.plan.words.copy (fun i lo _=>f.ix _ (by
        unfold PortRole.bank at lo;omega)) a.plan.bound
    · intro i hi
      exact (f.read _ (a.plan.bound _ hi)).trans (old i hi)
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
    f.val _ (by omega),f.val _ (by omega)]


theorem Spill.signed (f : Spill t u R x y)
    (a : Ready t u R x st rr book b labels num past) (wide : 128≤header t)
    (old : PortShadow.Signed u.n R x b book) :
    PortShadow.Signed u.n R y (priced b book) book := by
  unfold Spill at f
  have r:=(PortRole.space a.plan.arena wide).2.2
  have h:=PortScanArena.order t u
  have m:=PortScanArena.below t u
  have l:=a.plan.arena.above
  intro i hi
  rw [←old _ hi]
  unfold key
  rw [f.val _ (by unfold ptr PortShadow.base;omega),f.val _ (by unfold ptr PortShadow.base;omega)]

theorem Spill.exact (f : Spill t u R x y)
    (a : Ready t u R x st rr book b labels num past) (wide : 128≤header t)
    (old : Exact u.n R x b book) : Exact u.n R y (priced b book) book := by
  unfold Spill at f
  have r:=(PortRole.space a.plan.arena wide).2.2
  have gap:=a.bank.space.upper
  have h:=PortScanArena.order t u
  have m:=PortScanArena.below t u
  have l:=a.plan.arena.above
  intro i hi
  rw [←old _ hi]
  unfold key
  rw [f.val _ (by unfold ptr base;omega),f.val _ (by unfold ptr base;omega)]

#print axioms spillRun
#print axioms Spill.ready
#print axioms Spill.signed
#print axioms Spill.exact

end PortDeep
