import PortEpochChillFile
import PortEpochChillLedger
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


theorem box (m:h.Restart sc u routes) (s:Space t u x)
    (b:Plan t u R x r (compact u h routes).desk)
    (sh:Shell u (compact u h routes).desk.shelf (goods u h))
    (q:y.index (control t u.n+17)=stripe u.n R)
    (k:∀i<physical u.n,y.index (stripe u.n R+i)=0) :
    Available t u R y (goods u h):=by
  have pack : Indexed (span u) (PortChart.Exit.Reopen.Gauge.Heritage.post h routes)
      (PortChart.Exit.reserve h.board):=Indexed.station m.present.base m.present.even
  have key : (goods u h).cs=List.range (PortChart.Exit.reserve h.board).cs.length:=pack.dense.2
  have free (j:Nat) (off:j∉(goods u h).cs) : (goods u h).link j=(0,0):=by
    rw [key,List.mem_range] at off
    exact pack.blank (by omega)
  refine ⟨⟨?_,?_⟩,q⟩
  · intro i l off
    rw [k _ (by omega), k _ l, free i off]
  intro i _
  by_cases a:i∈(goods u h).cs
  · obtain ⟨left,right⟩:=sh.endsOf a
    exact ⟨b.bound _ (List.mem_append_left _ (List.mem_append_right _ left)),
      b.bound _ (List.mem_append_right _ (List.mem_append_right _ right))⟩
  have :=s.legal
  rw [free i a]
  simp only
  unfold physical
  omega

def fresh (u:Input F P) (a:Desk F P) :=
  queue (physical u.n) (lines u.m u.n) a.shelf.axes

structure SetUp (t:Table) (u:Input F P) (bid:PortPivot.Bid) (R:Nat) (h:Harvest F P)
    (routes:Nat→List Nat) (y:Ctrl F P) : Prop where
  file : files t u R h routes y
  locator : Locator y u.n R
  locked : Locked y u.n R (goods u h) (routed (span u) h routes)
  signed : PortShadow.Signed u.n R y (compact u h routes).desk (goods u h)
  board : PortStrips.Board t u R (compact u h routes).desk y
  banks : PortBatchArchive.Banks t u bid (initialLabels u h.board.B') y
  stored : Stored t u y (fresh u (compact u h routes).desk)
  cold : Available t u R y (goods u h)
  empty : y.result=[]

theorem shape (b:PortChart.Exit.Compact.Renewed sc u h routes storage) :
    Shell u (compact u h routes).desk.shelf (goods u h):=by
  have a:=b.state.mounted
  exact ⟨a.st.armed.ready.table,a.st.escrow.layout,a.stock.cab.top,a.st.escrow.own,a.st.escrow.real⟩

theorem shelter (e:Restocked sc t u bid R h p routes storage z x)
    (m:Coarse t u R x y) (floor:control t u.n+17≤R)
    (b:PortStrips.Board t u R (compact u h routes).desk y)
    (s:Stored t u y (fresh u (compact u h routes).desk))
    (c:Available t u R y (goods u h)) : SetUp t u bid R h routes y:=by
  have a:=e.current.plan
  have pos:=Nat.lt_of_lt_of_le a.space.legal.1 a.space.legal.2
  have sq:=Nat.mul_le_mul_left (physical u.n) e.current.bank.space.nonzero
  rw [Nat.mul_comm _ 64] at sq
  have eq:=m.home pos a.arena floor
  have f:=shape (readRenewal e)
  exact ⟨m.file floor e.current,
    e.locator.transport (fun i lo hi=>eq i (by unfold table at lo;omega) (by unfold handle at hi;omega)),
    e.locked.transfer (fun _ p=>a.bound _ (f.budAxis p))
      (fun i l r=>eq i (by unfold handle at l;omega) (by unfold handle at r;omega))
      (fun i l r=>eq i (by unfold depot at l;omega) (by unfold depot at r;omega)),
    m.signed e.signed,b,
    flagsKeep (fun _ lo hi=>m.low a.space a.arena _ (.inr lo) (.inl hi)) e.banks,
    s,c,m.res.trans e.empty⟩

def sort (t:Table) := (rebuild t ;;ₚ Cold.setup t) ;;ₚ PortFreshBank.program t
def sortFee (n:Nat) := 1500*mass n+1350*mass n+(70*physical n+37)

theorem sortRun (sc:Scalars P) (legal:u.Legal) (wide:128≤header t)
    (region:Fenced t u R h.board p)
    (restart:h.Restart sc u routes)
    (e:Restocked sc t u bid R h p routes storage z x) :
    ∃y,Runs sc u (sort t) x y (sortFee u.n) ∧ SetUp t u bid R h routes y:=by
  have floor:=region.low
  have A:=e.current.plan
  have sp:=A.space
  have ar:=A.arena
  have pos:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have gap:=before t u
  have hi:=ar.above
  have n:=e.current.bank.space.nonzero
  have cost:=(facts pos).1
  have lt:PortFreshBank.base t u≤top t u:=by unfold top;omega
  obtain ⟨y,a,d,b⟩:=rebuildRun sc legal wide region e
  have D:Coarse t u R x y:=Coarse.boardFrame d
  have dim:=(D.low sp ar 1 (by omega) (by omega)).trans A.size
  have inner:=(D.low sp ar 5 (by omega) (by omega)).trans e.current.live.live.factors.inner
  obtain ⟨v,r,f,ptr,q⟩:=Cold.setupRun sc (D.space sp ar) (D.arena sp ar) dim inner floor
  have DF:=D.trans (Coarse.cold f)
  obtain ⟨w,j,k,g⟩:=PortFreshBank.run sc (DF.space sp ar) A.sides (DF.encoded sp ar A.encoded)
  refine ⟨w,(a.seq r).seq j,shelter e (DF.trans (Coarse.bankFrame k)) floor ?_ g ?_⟩
  · apply b.copy
    intro i l e
    unfold PortStrips.base at l
    unfold PortStrips.output at e
    exact (k.same _ (by omega) (by omega)).trans (f.ix _ (by omega) (by omega)
      (.inl (by unfold stripe vault;omega)))
  · have t₀:=early sp
    refine box restart sp A (shape (readRenewal e))
      ((k.same _ (by omega) (by omega)).trans ptr) ?_
    intro i h
    exact (k.same _ (by unfold stripe vault;omega) (by unfold stripe vault;omega)).trans (q i h)

#print axioms sortRun
end PortEpoch.Later.Chill
