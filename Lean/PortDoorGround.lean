import PortDoorProcess
import PortDoorGuide
import PortClassRun
import PortDoorPeel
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

open PortArm.Stack (Keep)
theorem boardRead (p:Keep x y 10 27 A (A+N)) (i:Nat) (safe:49≤i∧i<A) :
    y.index i=x.index i:=p.same i (by omega) (by omega)
theorem readData (p:Keep x y 10 27 A (A+N)) (m:Data x M S U D s w routes N j)
    (mm:49≤M) (ml:M+N≤A) (ss:49≤S) (sl:S+N≤A):
    Data y M S U D s w routes N j:=
  ⟨fun i h=>(boardRead p _ (by omega)).trans (m.mask i h),
    fun i h l=>(boardRead p _ (by omega)).trans (m.ink i h l),
    fun i h=>by unfold PortDeadlineMerge.key;rw [p.val]; exact m.height i h,
    fun i h=>by unfold PortDeadlineMerge.key;rw [p.val]; exact m.cost i h⟩
theorem Row.carry (r:Row x A N I G U D s w routes j) (p:Keep x y 10 27 A (A+N)):
    Row y A N I G U D s w routes j:=by
  have a:=r.safe
  have b:=r.table
  have v:=r.low
  have h:=r.bud
  have l:=r.link
  have e:=boardRead p (I+3) (by omega)
  have f:=boardRead p (G+w.stalk j) (by omega)
  have g:=boardRead p I (by omega)
  have j₁:=boardRead p (I+1) (by omega)
  have z:=boardRead p (x.index (I+3)+x.index I) (by omega)
  refine ⟨a,g.symm ▸ l,b,h,?_,?_,?_,?_,?_⟩
  · rw [e];exact r.low
  · rw [f];exact r.high
  · rw [e,g,z,j₁];exact r.right
  · rw [e,g,z,j₁];exact r.left
  rw [e,f]
  exact readData p r.data v.1 v.2 r.high.1 r.high.2


variable {Q:Nat}
theorem Rows.carry (rows:Rows x A N Q G U D s w routes js) (m:Keep x y 10 27 A (A+N))
    (low:49≤Q) (high:Q+js.length≤A):
    Rows y A N Q G U D s w routes js:=by
  induction js generalizing Q with
  | nil=>trivial
  | cons j js ih=>
    rw [List.length_cons] at high
    refine ⟨?_,ih rows.2 (by omega) (by omega)⟩
    rw [boardRead m Q (by omega)]
    exact rows.1.carry m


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

structure Ground (B E C D U A N l : Nat): Prop where
  safe:49≤B
  raw:103≤E
  before:B+2*N≤E
  room:E+N≤A
  floor:49≤C
  free:C+N≤A
  signed:49≤D
  h:49≤U
  fit:l≤N

include c in
theorem Sites.area (z:grid) :
    Ground (P₀) (extent tb u) (ownerRow R u w k) (D₁) (U₁) (A₀) (N₀) (kids).length := by
  have bounds:=PortEpoch.Physical.Reader.zone z.ready.plan
  have b:=bounds.large
  have c₁:=bounds.roster
  have d:=bounds.start
  have r:=bounds.pool
  have hi:=z.ready.bank.space.nonzero
  have full:=z.ready.bank.space.upper
  have s:=z.ready.bank.short
  have nz:(kids).length≤N₀:=Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_reverse];exact s)
  have key₀:(w.link k).1<N₀:=z.ready.bank.link k c.mem
  have scale:=Nat.mul_le_mul_left (N₀) key₀
  rw [Nat.mul_succ] at scale
  unfold ownerRow PortOwnerView.layer PortShadow.base
  constructor <;> omega

theorem gridLimit (z:grid) : 2*grand u≤N₀:=by
  have h:=z.ready.plan.space.legal.2
  unfold PortController.grand ParityPriceDigits.count PortBill.physical
  unfold Input.n at h ⊢
  omega

include c
theorem Sites.allRows (z:grid) :
    Rows x F₀ N₀ ((P₀)+N₀) G₀ U₁ D₁ s (W) routes (kids) :=by
  have aux (Q:Nat) (js:List Nat) (block:PeelArray.Block x.index Q
      (js.map (priceAt (V₀) f))) (sublist:js⊆(kids)) :
      Rows x F₀ N₀ Q G₀ U₁ D₁ s (W) routes js:=by
    induction js generalizing Q with
    | nil=>trivial
    | cons j js ih=>
      refine ⟨?_,ih (Q+1) block.2 (fun i h=>sublist (List.mem_cons_of_mem _ h))⟩
      have head:x.index Q=priceAt (V₀) f j:=block.1
      rw [head]
      exact c.gridRow z (sublist List.mem_cons_self)
  exact aux _ _ z.block (fun _ h=>h)

omit c in
theorem allKids (z:grid) (d:Child w j k) : j∈(kids):=
  List.mem_filter.mpr ⟨List.mem_reverse.mpr d.key,(z.askFor j d.key).mpr d⟩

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
variable {M S U D A I R E Z : Nat} {y z : Ctrl F P} {js : List Nat}

variable {rr : PortRoster.Roster} {a₀:ForestLine.Executable.Shelf F} {tone:Nat→Nat}
open PortClass (group member side)
def shade (f:Nat→Nat) (t g i:Nat) :=
  if i=g then 0 else if i=t then 1 else if f i=0 then 0 else 1

structure Paint (q:Tiles) (N:Nat) (f:Nat→Nat) : Prop where
  port:∀i,i<N→(f i≠0↔i∈q.ports ∧ i≠q.t)
  pair:∀i,i<N→f i≠0→f i=q.pair i+1

theorem Paint.test {f:Nat→Nat} (p:Paint q N f) (h:q.Layout G) (hi:i<N):
    shade f q.t q.g i=1↔i∈q.ports ∧ i≠q.g :=by
  by_cases e:i=q.g
  · simp [shade,e]
  by_cases s:i=q.t
  · have m:q.t∈q.ports:=Tiles.listed.mpr ⟨h.tip,.inl rfl⟩
    rw [shade,ite_eq_right e,ite_eq_left s]
    exact iff_of_true rfl ⟨s.symm ▸ m,e⟩
  by_cases b:f i=0
  · simp [shade,e,s,b]
    intro m
    exact ((p.port i hi).mpr ⟨m,s⟩) b
  exact iff_of_true (by simp [shade,e,s,b]) ⟨((p.port i hi).mp b).1,e⟩

theorem Paint.panel {f:Nat→Nat} (p:Paint q N f) (h:q.Layout G)
    (showing:PortRoster.Shows N rr false a₀.rows a₀.cols)
    (clear:a₀.axes.Nodup)
    (bound:∀i∈q.ports,i<N)
    (sub₀:q.ports⊆a₀.axes) :
    Panel q a₀ (group N rr (shade f q.t q.g) true true)
       (group N rr (shade f q.t q.g) true false):=by
  have row : group N rr (shade f q.t q.g) true true ⊆ a₀.rows:=by
    intro i hi
    obtain ⟨l,_,z⟩:=member.mp hi
    exact (showing.rows i l).mp z
  have col : group N rr (shade f q.t q.g) true false ⊆ a₀.cols:=by
    intro i hi
    obtain ⟨l,_,z⟩:=member.mp hi
    exact (showing.cols i l).mp z
  refine ⟨List.nodup_append.mpr ⟨List.nodup_range.filter _, List.nodup_range.filter _,?_⟩,row,col,?_⟩
  · intro i m j l;exact (List.nodup_append.mp clear).2.2 i (row m) j (col l)
  intro i
  rw [List.mem_append,member,member]
  constructor
  · rintro (⟨l,z,_⟩|⟨l,z,_⟩) <;>exact (p.test h l).mp z
  intro b
  have l:=bound i b.1
  have z:=(p.test h l).mpr b
  rcases List.mem_append.mp (sub₀ b.1) with r|r
  · exact .inl ⟨l,z,(showing.rows i l).mpr r⟩
  exact .inr ⟨l,z,(showing.cols i l).mpr r⟩

#print axioms boardRead
#print axioms readData
#print axioms Row.carry
#print axioms Rows.carry
#print axioms Sites.area
#print axioms gridLimit
#print axioms Sites.allRows
#print axioms allKids
#print axioms Paint.test
#print axioms Paint.panel
end PortChart.Exit.Doorway
