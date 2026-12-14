import PortEpochChillFrame
namespace PortEpoch.Later.Chill
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf Frontline)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open PortScanArena (Arena)
open PortGauge.Trim.Yard (vault Fenced allocate)
open PortChart.Exit (Books Harvest Mirror reserve graph)
open PortChart.Exit.Compact (capacity Indexed accounts)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortController (grand span)
open PortSeat (Restocked compact goods packed)
open PortLedger (Record cuts)
open BoardCalendar (Sample Log)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V W : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}
  {num past : Nat→Nat} {w : Books P}
  {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {bid:PortPivot.Bid} {h:Harvest F P}
  {routes:Nat→List Nat} {storage:Nat→Nat→List Nat}
  {b:Shelf F} {sheet:Sheet F P}
open PortFreshBank (Space Stored top before)
open PortGauge.Reroll (control)
open PortEpoch.Physical.Reader.Clean (stripe)
open PortScanArena (mark limit)
open PortChart (archive extent positions queueBase flags)
open PortRole (bank)
open PortGauge.Trim.Yard (facts under)
open PortGauge.Trim.Yard.Files (rootCell mirror priceAt)
open PortGauge.Trim.Yard.Files.Repair (charged)
open PortArm.Donor (Tagged)
open PortRefresh (Plan)
open PortSeat (Locked Locator handle depot table)
open PortChart.Exit.Reopen (bud)
open PortFreshPairs (queue)
open PortBill (lines)
open PortBufferStart (blank)


theorem Coarse.plan (f:Coarse t u R x y) (floor:control t u.n+17≤R)
    (b:Plan t u R x r d) : Plan t u R y r d:=by
  have pos:=Nat.lt_of_lt_of_le b.space.legal.1 b.space.legal.2
  have g:=f.band pos b.arena floor
  have gap:=(facts pos).1
  have small:=before t u
  have dir:=b.dir.copy (y:=y) (fun i l e=>g _ (by unfold mark at l;omega)
    (by unfold PortArm.limit mark at e;unfold stripe vault;omega))
  have same : PortRole.Same u.n R x y:=by
    intro i lo hi;unfold bank at lo hi
    exact g _ (by omega) (by unfold stripe vault;omega)
  refine ⟨f.arena b.space b.arena,f.space b.space b.arena,
    (f.low b.space b.arena 1 (by omega) (by omega)).trans b.size,dir,
    f.encoded b.space b.arena b.encoded,b.sides,b.clear,b.bound,b.words.copy same b.bound,?_⟩
  intro i mi
  unfold PortDeadlineMerge.key
  rw [f.val]
  exact b.prices _ mi

theorem Coarse.file (f:Coarse t u R x y) (floor:control t u.n+17≤R)
    (b:PortGauge.Trim.Yard.Files.Repair.Ready t u R x s r w d ds num past) :
    PortGauge.Trim.Yard.Files.Repair.Ready t u R y s r w d ds num past:=by
  have q:=f.plan floor b.plan
  have pos:=Nat.lt_of_lt_of_le b.plan.space.legal.1 b.plan.space.legal.2
  have sm:=f.band pos b.plan.arena floor
  have same:=f.home pos b.plan.arena floor
  have n:=b.bank.space.nonzero
  have upper:=b.bank.space.upper
  have gap:=Nat.mul_le_mul_left (physical u.n) n
  rw [Nat.mul_comm _ 64] at gap
  have tags : Tagged (mark u.n R) (physical u.n) y ds:=by
    intro i l
    exact (sm _ (by unfold PortArm.Donor.bank mark;omega)
      (by unfold PortArm.Donor.bank mark stripe;omega)).trans (b.tags i l)
  have fees : ∀k∈w.cs, PortGauge.Deck.value y (priceAt (vault u.n R) num k)=w.q k:=by
    intro k mk
    rw [PortGauge.Deck.value,f.val]
    exact (b.bank.data k mk).fee
  have reg : ∀i,rootCell R (physical u.n)≤i→i≤rootCell R (physical u.n)+1→y.index i=x.index i:=by
    intro i l h
    unfold rootCell at l h
    exact sm _ (by omega) (by unfold stripe;omega)
  exact ⟨q,f.buffer b.plan.space b.plan.arena floor b.live,tags,
    ⟨(reg _ (by omega) (by omega)).trans b.reg.base,
      (reg _ (by omega) (by omega)).trans b.reg.endAt⟩,
    charged b.bank.toHome ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩ (fun i l r=>same i l (by omega)) fees,
    b.bank.space,q.dir,b.bank.link,
    b.bank.keys.move (fun i l r=>same _ (by unfold mirror at l;omega) (by omega))⟩

theorem flagsKeep
    (k:∀i,48<i→i<PortFreshBank.base t u→y.index i=x.index i)
    {L:Labels} (m:PortBatchArchive.Banks t u bid L x) : PortBatchArchive.Banks t u bid L y:=by
  have b := before t u
  have a : flags t u.n+ParityPriceDigits.count u=queueBase t u := rfl
  have e : positions t u+ParityPriceDigits.count u+physical u.n=PortFreshBank.base t u := rfl
  have lo : 49<flags t u.n := by unfold flags;omega
  have hi : flags t u.n≤positions t u := by unfold positions queueBase;omega
  exact ⟨m.tracked.move (fun i p=>k _ (by omega) (by omega)) (fun i p=>k _ (by omega) (by omega)),
    m.manifest.move (fun i p q=>k _ (by omega) (by omega)),
    by rw [k (header t+1) (by omega) (by omega)];exact m.room⟩

theorem Coarse.signed (f:Coarse t u R x y) (b:PortShadow.Signed u.n R x d w) :
    PortShadow.Signed u.n R y d w:=by
  intro i l
  unfold PortDeadlineMerge.key
  rw [f.val]
  exact b _ l

#print axioms Coarse.file
end PortEpoch.Later.Chill
