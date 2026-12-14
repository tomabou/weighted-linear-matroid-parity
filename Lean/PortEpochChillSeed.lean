import PortEpochChillSort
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

open PortOwnerView (Cached)
open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Compact (routed)
open PortStrips.Restart (rebuild rebuildRun)
open PortSeat (files)
open PortEpoch.Physical.Reader.Clean (Available)
variable {p:PortGauge.Trim.Region}


theorem SetUp.transfer (e:SetUp t u bid R h routes x) (floor:control t u.n+17≤R)
    (sh:Shell u (compact u h routes).desk.shelf (goods u h))
    (file:files t u R h routes y) (signed:PortShadow.Signed u.n R y (compact u h routes).desk (goods u h))
    (res:y.result=x.result)
    (low:∀i,48<i→i<PortStrips.output u.n R→y.index i=x.index i)
    (high:∀i,vault u.n R≤i→i<vault u.n R+6*(physical u.n*physical u.n)→y.index i=x.index i) :
    SetUp t u bid R h routes y:=by
  have n:=e.file.bank.space.nonzero
  have sq:=Nat.mul_le_mul_left (physical u.n) n
  rw [Nat.mul_comm _ 64] at sq
  have b:=before t u
  have gap:=e.file.plan.arena.above
  have floor':PortFreshBank.base t u≤top t u:=by unfold top;omega
  have address:=early e.file.plan.space
  have top':=e.file.bank.space.upper
  unfold PortStrips.output at low
  have budSmall : ∀i∈(goods u h).cs,bud (goods u h) i <physical u.n:=
    fun _ l=>e.file.plan.bound _ (sh.budAxis l)
  refine ⟨file,
    e.locator.transport (fun i lo hi=>high i (by unfold table at lo;omega) (by unfold handle at hi;omega)),
    e.locked.transfer budSmall
      (fun i l r=>high i (by unfold handle at l;omega) (by unfold handle at r;omega))
      (fun i l r=>high i (by unfold depot at l;omega) (by unfold depot at r;omega)),signed,
    e.board.copy (fun i l r=>low _ (by unfold PortStrips.base at l;omega) r),
    flagsKeep (fun _ lo hi=>low _ lo (by omega)) e.banks,
    e.stored.keep (fun i l r=>low i (by omega) (by omega)),
    ⟨e.cold.toDense.move (fun i l r=>high _ (by unfold stripe at l;omega) (by unfold stripe at r;omega)),
      (low _ (by omega) (by omega)).trans e.cold.pointer⟩,
    res.trans e.empty⟩

structure Initialized (t:Table) (u:Input F P) (bid:PortPivot.Bid) (R:Nat) (h:Harvest F P)
    (routes:Nat→List Nat) (y:Ctrl F P) : Prop extends SetUp t u bid R h routes y where
  cache : Cached y (physical u.n) R (vault u.n R) (goods u h)
  deep : PortDeep.Exact u.n R y (compact u h routes).desk (goods u h)

def reset (t:Table) := PortOwnerView.Machine.reset t ;;ₚ PortDeep.transfer t false
def resetFee (n:Nat) := 120*(physical n*physical n)+(488*physical n+75)

theorem SetUp.seedRun (e:SetUp t u bid R h routes x) (sc:Scalars P)
    (wide:128≤header t) (floor:control t u.n+17≤R)
    (sh:Shell u (compact u h routes).desk.shelf (goods u h)) :
    ∃y,Runs sc u (reset t) x y (resetFee u.n) ∧ Initialized t u bid R h routes y:=by
  have n:=e.file.bank.space.nonzero
  have upper:=e.file.bank.space.upper
  obtain ⟨y,p,f⟩:=PortOwnerView.Machine.resetRun sc e.file sh
  obtain ⟨z,q,g,deep⟩:=PortDeep.seedRun sc f.ready wide (fun _ _=>rfl)
  have val:PortShadow.Signed u.n R y (compact u h routes).desk (goods u h):=by
    intro i l
    unfold PortDeadlineMerge.key;rw [f.val]
    exact e.signed _ l
  have first : SetUp t u bid R h routes z:=by
    refine e.transfer floor sh (g.ready f.ready wide) (g.signed f.ready wide val) (g.res.trans f.res) ?_ ?_
    · intro i l r
      unfold PortStrips.output at r
      exact (g.ix _ (by omega)).trans (f.toRelay.low e.file.bank.space _ (by omega)
        (by unfold PortOwnerView.index;omega))
    intro i l r
    exact (g.ix _ (by omega)).trans (f.toRelay.bank e.file.bank.space _ l r)
  exact ⟨z,p.seq q,first,Cached.keep (by omega) f.cached e.file.bank.link
    (fun i hi=>g.ix _ (by unfold PortOwnerView.Fence PortOwnerView.index at hi;omega)),deep⟩

def activate (t:Table) := sort t ;;ₚ reset t
def fee (n:Nat) := sortFee n+resetFee n

theorem budget (pos:0<n) : fee n+1≤5000*mass n:=by
  have a:=facts pos
  have m:64≤physical n:=by unfold physical;omega
  unfold fee sortFee resetFee mass
  omega

theorem activateRun (sc:Scalars P) (legal:u.Legal) (wide:128≤header t)
    (region:Fenced t u R h.board p)
    (restart:h.Restart sc u routes)
    (e:Restocked sc t u bid R h p routes storage z x) :
    ∃y,Runs sc u (activate t) x y (fee u.n) ∧ Initialized t u bid R h routes y:=by
  obtain ⟨v,q,k⟩:=sortRun sc legal wide region restart e
  obtain ⟨y,r,a⟩:=k.seedRun sc wide region.low (shape (readRenewal e))
  exact ⟨y,q.seq r,a⟩

#print axioms activateRun
#print axioms budget
end PortEpoch.Later.Chill
