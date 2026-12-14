import PortEpochBounds
/-! Exact frame for the entire loaded chart, cap authority, and the
immutable hooks/locator the later compact phase requires. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

open PortGauge.Trim.Yard.Files (mirror)
variable {ms : Nat→Option Nat}
abbrev Valid (t : TensorBlocks.Table) (u : Input F P) (R : Nat) (x : Ctrl F P)
    (s : FiveStore.Store F) (rr : Roster) (w : Books P) (a : Desk F P)
    (ms : Nat→Option Nat) (f past : Nat→Nat) :=
  PortGauge.Trim.Yard.Files.Repair.Ready t u R x s rr w a ms f past

theorem Frame.plan (c : Frame t u x y) (v : Plan t u R x rr a) : Plan t u R y rr a := by
  have d:=zone v
  have e:=v.space
  have h:=v.arena
  have m:=d.floor;have b:=d.lo;have u₀:=d.room;have l:=d.large
  have f:=d.roster;have p:=d.pool
  have hi : y.index (header t+1)=x.index (header t+1):=c.held d _ (by omega) (by omega)
  refine ⟨⟨h.above,by rw [hi];exact h.safe,
      (c.held d _ (by omega) (by omega)).trans h.first,
      (c.held d _ (by omega) (by omega)).trans h.last⟩,
    ⟨⟨(c.held d _ (by omega) (by omega)).trans e.dim,
      (c.held d _ (by omega) (by omega)).trans e.pairs,e.small,by rw [hi];exact e.room⟩,
      (c.held d _ (by omega) (by omega)).trans e.rank,by rw [hi];exact e.high,e.even,e.legal⟩,
    (c.held d _ (by decide) (by omega)).trans v.size,v.dir.copy ?_,?_, v.sides,v.clear,v.bound,?_,?_⟩
  · intro i q _
    unfold mark at q
    exact c.high d _ (by omega)
  · intro i q
    change i<physical u.n at q
    rw [c.held d _ (by omega) (by omega)]
    exact v.encoded i q
  · intro i q
    rw [c.high d _ (by unfold PortRole.bank;omega)]
    exact v.words i q
  intro i q
  have prior:=v.prices i q
  unfold PortDeadlineMerge.key PortLaunch.Records.ptr at prior ⊢
  rw [c.prices _ (by omega),c.prices _ (by omega),prior]

theorem Frame.files (c : Frame t u x y) (d : Zone t u R x)
    (j : Nat) (l : vault u.n R≤j) : y.index j=x.index j := c.high d j (Nat.le_trans d.ceiling l)

theorem Frame.authority (c : Frame t u x y) (d : Zone t u R x)
    (b : Authority x u.n R (vault u.n R) w a ms f past) :
    Authority y u.n R (vault u.n R) w a ms f past := by
  have v:=d.ceiling
  have l:=d.large
  have e:=d.roster
  have f:=d.pool
  have r:=d.start
  refine ⟨⟨b.distinct,b.short,b.inside,b.unique,?_,?_⟩,b.space,b.dir.copy ?_,b.link,b.keys.move ?_⟩
  · intro k m
    obtain ⟨lo,_,g,_⟩:=b.interval m
    refine (b.data k m).move (fun i h _=>c.files d i (by omega)) (fun i h _=>c.files d i (by omega)) ?_
    unfold PortGauge.Deck.value
    rw [c.prices _ (by omega),c.prices _ (by omega)]
  · intro k m
    have q:=b.address k m
    exact ⟨(c.files d _ (by unfold links;omega)).trans q.price,(c.files d _ (by unfold links;omega)).trans q.left,
      (c.files d _ (by unfold links;omega)).trans q.right⟩
  · intro i q _
    unfold mark at q
    exact c.high d i (by omega)
  · intro i q _
    unfold mirror at q
    exact c.files d i (by omega)

theorem Frame.ready (c : Frame t u x y) (v : Valid t u R x s rr w a ms f past) :
    Valid t u R y s rr w a ms f past := by
  have d:=zone v.plan
  refine ⟨c.plan v.plan,c.live d v.live,?_,⟨?_,?_⟩,c.authority d v.bank⟩
  · intro i h
    rw [c.high d _ (by unfold PortArm.Donor.bank mark;omega)]
    exact v.tags i h
  · exact (c.high d _ (by unfold rootCell;omega)).trans v.reg.base
  exact (c.high d _ (by unfold rootCell;omega)).trans v.reg.endAt

theorem Frame.hooks (c : Frame t u x y) (d : Zone t u R x)
    (h : Hooks x u.n R w routes) : Hooks y u.n R w routes := by
  intro j m
  obtain ⟨lo,hi,rep⟩:=h j m
  dsimp only
  rw [c.files d _ (by unfold PortSeat.handle;omega)]
  refine ⟨lo,hi,?_⟩
  intro i b v
  rw [c.files d _ (by unfold PortSeat.depot at lo;omega)]
  exact rep i b v

theorem Frame.loc (c : Frame t u x y) (d : Zone t u R x)
    (h : Locator x u.n R) : Locator y u.n R :=
  h.transport (fun _ m _=>c.files d _ (by unfold PortSeat.table at m;omega))

#print axioms Frame.ready
#print axioms Frame.hooks
#print axioms Frame.loc

end PortEpoch.Physical.Reader

