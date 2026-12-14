import PortDoorPrepare
import PortDoorStaged
namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
open PortEpoch.Physical.Sparse (raw_iff)
open PortOwnerView (Reveal)
open Reopen (cabin_iff)
variable (c : Sites a k)
local notation "J" => (grand u+j)
local notation "W" => (w.tick s.desk s.mark δ)
local notation "N₀" => (PortBill.physical u.n)
local notation "sub" => (List.filter (w.sets j) (L₀))
local notation "pt" => Tiles.port (TQ) (J)

open PortEpoch.Physical.Reader.Bit (Mask visible)
open PortController (fullLabels totalColumns)
variable {x : Ctrl F P} {B C : Nat}

open PortDoorExec (Fade Soft fixed rodRun attachRun joinRun attach join)
open ParityMachine ParityRectRun PortChart
variable {M S U D A I G R E Z : Nat} {y z : Ctrl F P} {js : List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt slots masks)
open PortEpoch.Physical.Door (Tableau)
open PortEpoch.Physical.Reader.Bit (ownerRow)
open TensorBlocks (Table)
variable {tb:Table} {e₀:FiveStore.Store F} {rr:PortRoster.Roster}
  {d:Desk F P} {ds:Nat→Option Nat} {f past:Nat→Nat} {ask:Nat→Bool}
local notation "grid" => Tableau tb u R x e₀ rr s w routes storage d ds f past δ k ask
local notation "V₀" => vault u.n R
local notation "P₀" => queueBase tb u
local notation "A₀" => (V₀+8*(N₀*N₀))
local notation "F₀" => (A₀+4*N₀)
local notation "G₀" => PortSeat.handle u.n R
local notation "U₁" => (V₀+8*N₀)
local notation "D₁" => PortShadow.base u.n R
local notation "kids" => w.cs.reverse.filter ask

open PortScanArena (mark Arena Protected limit)
open PortEpoch.Physical.Reader (Valid zone)
open PortClip (Live)
open PortGauge.Trim.Yard.Files (links mirror rootCell)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open StencilPort (header)
open StencilStartup (directory)
open FiveBound (width)
open PortDoorExec (SliceFrame)
local notation "C₀" => (A₀+12*N₀)
local notation "B₀" => (A₀+6*N₀)
local notation "r₀" => Station.father s.desk (D₀)
local notation "Q₀" => Valid tb u R
variable {v b:Ctrl F P}

structure Wall (tb:Table) (A:Nat) (x y:Ctrl F P):Prop where
  same:∀i,header tb≤i→i<A→y.index i=x.index i
  val:∀i,16≤i→y.value i=x.value i
  field:∀i,3≤i→y.field i=x.field i
  res:y.result=x.result

theorem Wall.trans (f:Wall tb A x y) (g:Wall tb A y z):Wall tb A x z :=
  ⟨fun _ l m=>(g.same _ l m).trans (f.same _ l m),fun _ l=>(g.val _ l).trans (f.val _ l),
    fun _ l=>(g.field _ l).trans (f.field _ l),g.res.trans f.res⟩

theorem Wall.restored (z:grid) (p:Wall tb (A₀) x y) (buf:Live tb u e₀ y):
    Q₀ y e₀ rr (W) d ds f past:=by
  have a₀:=z.ready.plan
  have r:=zone a₀
  have hi:=z.ready.bank.space.upper
  have n:=z.ready.bank.space.nonzero
  have h:=r.floor
  have e:=r.lo
  have m:=r.room
  have b₁:=r.large
  have room:=r.roster
  have b₂:=r.pool
  have start:=r.start
  have old:=a₀.space
  have ar:=a₀.arena
  have head:y.index (header tb+1)=x.index (header tb+1):=p.same _ (by omega) (by omega)
  have post:Arena tb u R y:=
    ⟨ar.above,by rw[head];exact ar.safe,(p.same _ (by omega) (by omega)).trans ar.first,
      (p.same _ (by omega) (by omega)).trans ar.last⟩
  have space:PortFreshBank.Space tb u y:=
    ⟨⟨(p.same _ (by omega) (by omega)).trans old.dim,(p.same _ (by omega) (by omega)).trans old.pairs,
      old.small,by rw[head];exact old.room⟩,
      (p.same _ (by omega) (by omega)).trans old.rank,by rw[head];exact old.high,old.even,old.legal⟩
  have clear (i) (lo:mark u.n R≤i) (up:i<PortArm.limit (mark u.n R) (N₀)):
      y.index i=x.index i:=p.same _ (by unfold mark at lo;omega)
        (by unfold PortArm.limit mark at up;omega)
  have dir:=a₀.dir.copy clear
  have guard:PortRefresh.Plan tb u R y rr d:=by
    refine ⟨post,space,buf.live.factors.dim,dir,?_,a₀.sides,a₀.clear,a₀.bound,?_,?_⟩
    · intro i q
      change i<N₀ at q
      rw[p.same _ (by omega) (by omega)]
      exact a₀.encoded i q
    · intro i q
      have sm:=a₀.bound _ q
      rw[p.same _ (by unfold PortRole.bank;omega) (by unfold PortRole.bank;omega)]
      exact a₀.words i q
    intro i q
    have prior:=a₀.prices i q
    unfold PortDeadlineMerge.key PortLaunch.Records.ptr at prior ⊢
    rw[p.val _ (by omega),p.val _ (by omega),prior]
  have auth:=z.ready.bank
  have quad:=Nat.mul_le_mul_left (N₀) n
  have newBank:Authority y u.n R (V₀) (W) d ds f past:=by
    refine ⟨⟨auth.distinct,auth.short,auth.inside,auth.unique,?_,?_⟩,auth.space,dir,auth.link,auth.keys.move ?_⟩
    · intro k mk
      obtain ⟨low,upper,lower,high⟩:=auth.interval mk
      refine (auth.data k mk).move (fun i l r=>p.same i (by omega) (by omega))
        (fun i l r=>p.same i (by omega) (by omega)) ?_
      unfold PortGauge.Deck.value
      rw[p.val _ (by omega),p.val _ (by omega)]
    · intro k mk
      have q:=auth.address k mk
      rw [List.length_reverse] at mk
      have sm:=auth.short
      exact ⟨(p.same _ (by unfold links;omega) (by unfold links;omega)).trans q.price,
        (p.same _ (by unfold links;omega) (by unfold links;omega)).trans q.left,
        (p.same _ (by unfold links;omega) (by unfold links;omega)).trans q.right⟩
    intro i l r
    unfold mirror at l
    exact p.same _ (by omega) (by omega)
  refine ⟨guard,buf,?_,⟨?_,?_⟩,newBank⟩
  · intro i q
    rw[p.same _ (by unfold PortArm.Donor.bank mark;omega) (by unfold PortArm.Donor.bank mark;omega)]
    exact z.ready.tags i q
  · exact (p.same _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans z.ready.reg.base
  exact (p.same _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans z.ready.reg.endAt

theorem attic (z:grid) : A₀+18*N₀≤limit u.n R:=by
  have n:=z.ready.bank.space.nonzero
  have quad:=Nat.mul_le_mul_left (N₀) n
  have pos:0<u.n:=by unfold PortBill.physical at n;omega
  have lo:=PortGauge.Trim.Yard.gap R pos
  have p:=(PortGauge.Trim.Yard.fence R pos).2.1
  unfold PortGauge.Trim.Yard.endBox at p
  omega

#print axioms Wall.trans
#print axioms Wall.restored
#print axioms attic
end PortChart.Exit.Doorway
