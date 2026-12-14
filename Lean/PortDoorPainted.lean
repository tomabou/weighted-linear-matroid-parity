import PortDoorGround
import PortDoorPrep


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

open PortDoorExec (primeRun assignRun setup)
open PortArm.Stack (Keep)

include c
theorem Sites.gridStart (z:grid) :
    ∃y,Runs sc u PortDoorExec.setup x y ((29*N₀+11)+(22*N₀+9)) ∧
      Keep x y 10 27 F₀ (F₀+N₀) ∧
      Track y P₀ F₀ G₀ U₁ D₁ N₀ ((P₀)+N₀+(kids).length) (Y) (2*grand u) ∧
      y.index 25=P₀+N₀ ∧
      marks (fun i=>y.index (F₀+i)) (TQ) (grand u) [] N₀ :=by
  have env:=c.area z
  have lo:=env.safe
  have hi:=env.before
  have free:=env.room
  have nonzero:=z.ready.bank.space.nonzero
  obtain ⟨v,r,m,b⟩:=primeRun sc u z.size z.work z.count z.queue z.row lo env.floor (by omega) env.free
  have eq (i) (u:i<10∨21<i) (v₀:i<49) := m.same i u (by omega)
  obtain ⟨y,t,f,stop,cur,address,meter⟩:=assignRun sc u
    ((eq 1 (by decide) (by decide)).trans z.size)
    ((eq 37 (by decide) (by decide)).trans z.work)
    ((eq 36 (by decide) (by decide)).trans z.vaultAt)
    ((eq 41 (by decide) (by decide)).trans z.queue)
  have fix (i) (u:i<10∨27<i) (v₀:i<49):y.index i=x.index i:=
    (f.same i u).trans (eq _ (by omega) v₀)
  have paint:=c.initial z.mask (fun i hi=>z.cache.cells _ c.mem i hi)
  refine ⟨_,r.seq t,
    ⟨?_,f.field.trans m.field,f.val.trans m.val,f.res.trans m.res⟩,
    ⟨(fix _ (by decide) (by decide)).trans z.size,stop.trans ((eq _ (by decide) (by decide)).trans z.endAt),
      address,meter,(fix _ (by decide) (by decide)).trans z.gate,
      (fix _ (by decide) (by decide)).trans z.count,(fix _ (by decide) (by decide)).trans z.base,
      (fix _ (by decide) (by decide)).trans z.handleAt,(fix _ (by decide) (by decide)).trans z.queue,
      lo,by omega,env.h,env.signed⟩,cur,?_⟩
  · intro i a₁ a₂;exact (f.same i a₁).trans (m.same i (by omega) (by omega))
  intro i h
  dsimp only
  rw [f.same _ (by omega),b i h]
  exact paint i h
end PortChart.Exit.Doorway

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

def grow := PortDoorExec.setup ;;ₚ children
def findFee (N d:Nat):=((29*N+11)+(22*N+9))+steps N d

structure Masked (x y:Ctrl F P) (A N:Nat) (q:Tiles):Prop where
  same:∀i,i<10∨31<i→i<A+4*N∨A+5*N≤i→y.index i=x.index i
  val:∀i,i<12∨13<i→y.value i=x.value i
  field:y.field=x.field
  res:y.result=x.result
  partner:y.index 26=A+4*N
  paint: Paint q N (fun i=>y.index (A+4*N+i))

include c
theorem Sites.growRun (z:grid):
    ∃y,Runs sc u grow x y (findFee (N₀) (kids).length) ∧ Masked x y A₀ N₀ (TQ):=by
  obtain ⟨v,r,m,p,l,h⟩:=c.gridStart z
  have e:=c.area z
  have bb:=e.safe
  have Q:=e.before
  have A:=e.room
  have short:=e.fit
  have safe:Mask v P₀ N₀ u w k (L₀):=by
    intro i h
    rw [m.same _ (by omega) (by omega),z.mask i h]
  have rows:=Rows.carry (c.allRows z) m (by omega) (by omega)
  obtain ⟨y,g,b,t⟩:=c.childrenRun (gridLimit z) (boundGrid z) safe p
      (fun j w=>childGrid z w) rows l rfl (by omega) (by omega) h
  have all (j) (d:Child w j k):j∈(kids).reverse++[]:=
    List.mem_append.mpr (.inl (List.mem_reverse.mpr (allKids z d)))
  exact ⟨_,r.seq g,⟨fun i a n=>(b.same i (by unfold fixed;omega) (by omega) (by omega)).trans
      (m.same _ (by omega) (by omega)),fun i h=>(b.val _ h).trans (congrFun m.val i),
    b.field.trans m.field,b.res.trans m.res,(p.keep b).address,
    ⟨fun i h=>(c.done all t h).1,fun i h=>(c.done all t h).2⟩⟩⟩

#print axioms Sites.gridStart
#print axioms Sites.growRun
end PortChart.Exit.Doorway
