import PortDoorGuide
import BoardChronicleDoorTableau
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

include c
theorem Sites.childRun
    (d:Child w j k)
    (lim:2*grand u≤N) (bd:∀i∈s.desk.shelf.axes,i<N)
    (ms:Mask x B N u w k (L₀))
    (p:Track x B A G U D N E (Y) (2*grand u))
    (r:Row x A N I G U D s (W) routes j)
    (pos:49≤x.index 25) (at₀:x.index (x.index 25)=I)
    (old:marks (fun i=>x.index (A+i)) (TQ) (grand u) js N) :
    ∃y,Runs sc u child x y (68*N+70) ∧ Wash A N x y ∧
      y.index 25=x.index 25+1 ∧ marks (fun i=>y.index (A+i)) (TQ) (grand u) (j::js) N :=by
  obtain ⟨bb,aa,uu,dd⟩:=p.safe
  obtain ⟨v,q,f,zero,mask,stalk,tip,stripe,flag⟩:=attachRun sc u rfl at₀ pos r.safe.1
    rfl r.low.1 r.link p.table p.bits r.table.1 bb r.right r.left r.bud
  have fx:=Wash.soft A N f
  have p₁:=p.keep fx
  have r₁:=r.move fx uu dd
  have args:Entry v B D U N (v.index (I+3)) (v.index (G+w.stalk j)) (Y) (w.tip j) (2*grand u):=by
    have hl:=r.safe
    have t:=r.table
    have h:w.stalk j<N:=r.bud
    rw [fx.read (I+3) (by omega),fx.read (G+w.stalk j) (by omega)]
    exact ⟨p₁.size,p₁.meter,mask,tip,stripe,p₁.gate,p₁.top,p₁.signed,p₁.bits⟩
  have paint:marks (fun i=>v.index (A+i)) (TQ) (grand u) js N := by
    have eq : (fun i=>v.index (A+i))=(fun i=>x.index (A+i)) :=
      funext fun i=>f.same _ (by unfold fixed;omega)
    rw [eq];exact old
  change v.index 14=x.index (B+w.stalk j) at flag
  rw [←f.same (B+w.stalk j) (by unfold fixed;omega)] at flag
  obtain ⟨z,g,b,pos₁,paint₁⟩:=c.tested d lim bd (fx.mask ms bb aa) p₁ r₁ args stalk zero flag paint
  refine ⟨_,((q.seq g).seq (straight sc u z [.inc 25])).mono
    (by change _+1≤_;omega),(fx.trans b).trans ⟨?_,fun _ _=>rfl,rfl,rfl⟩,?_,?_⟩
  · intro i _ t _;exact set_ne _ _ t
  · change z.index 25+1=_
    rw [pos₁,f.same _ (by unfold fixed;omega)]
  have eq : (fun i=>(after sc z [.inc 25]).index (A+i))=(fun i=>z.index (A+i)) :=
    funext fun i=>set_ne _ _ (by omega)
  rw [eq]; exact paint₁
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

def children := loop (.le 24 25) child
def steps (N d:Nat):=d*(68*N+72)+1

def Rows (x:Ctrl F P) (A N Q G U D:Nat) (s:Frontline F P) (w:Books P)
    (routes:Nat→List Nat) : List Nat→Prop
  | []=>True
  | j::tail=>Row x A N (x.index Q) G U D s w routes j ∧
      Rows x A N (Q+1) G U D s w routes tail

variable {Q : Nat}

theorem Rows.keep (rows:Rows x A N Q G U D s w routes js) (m:Wash A N x y)
    (uu:49≤U) (dd:49≤D) (low:49≤Q) (high:Q+js.length≤A):
    Rows y A N Q G U D s w routes js:=by
  induction js generalizing Q with
  | nil=>trivial
  | cons j js ih=>
    rw [List.length_cons] at high
    refine ⟨?_,ih rows.2 (by omega) (by omega)⟩
    rw [m.read Q (by omega)]
    exact rows.1.move m uu dd

include c
theorem Sites.childrenRun {prev:List Nat}
    (lim:2*grand u≤N) (bd:∀i∈s.desk.shelf.axes,i<N)
    (ms:Mask x B N u w k (L₀))
    (p:Track x B A G U D N E (Y) (2*grand u))
    (ds:∀j∈js,Child w j k)
    (r:Rows x A N Q G U D s (W) routes js)
    (pos:x.index 25=Q) (last:E=Q+js.length)
    (lo:49≤Q) (hi:E≤A)
    (old:marks (fun i=>x.index (A+i)) (TQ) (grand u) prev N) :
    ∃y,Runs sc u children x y (steps N js.length) ∧ Wash A N x y ∧
      marks (fun i=>y.index (A+i)) (TQ) (grand u) (js.reverse++prev) N :=by
  induction js generalizing x Q prev with
  | nil =>
    have done:test x (.le 24 25):=by rw [test,p.last,pos,last];simp
    exact ⟨x,(Runs.stop sc u done child).mono (by simp [steps]),⟨fun _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩,old⟩
  | cons j js ih =>
    rw [List.length_cons] at last ⊢
    have go:¬test x (.le 24 25):=by rw [test,p.last,pos];omega
    obtain ⟨v,a₁,m₁,e₁,p₁⟩:=c.childRun (ds j List.mem_cons_self) lim bd ms p r.1
      (by omega) (by rw [pos]) old
    obtain ⟨bb,aa,uu,dd⟩:=p.safe
    obtain ⟨y,b,m₂,p₂⟩:=ih (m₁.mask ms bb aa) (p.keep m₁)
      (fun i h=>ds i (List.mem_cons_of_mem _ h))
      (Rows.keep r.2 m₁ uu dd (by omega) (by omega))
      (e₁.trans (by rw [pos])) (by omega) (by omega) p₁
    exact ⟨_,(Runs.again go a₁ b).mono (by unfold steps;rw [Nat.succ_mul js.length];omega),
      m₁.trans m₂,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using! p₂⟩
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

theorem boundGrid (z:grid) : ∀i∈s.desk.shelf.axes,i<N₀:=by
  rw [←z.shelf];exact z.ready.plan.bound

theorem childGrid (z:grid) (m:j∈kids) : Child w j k:=by
  obtain ⟨p,b⟩:=List.mem_filter.mp m
  exact (z.askFor _ (List.mem_reverse.mp p)).mp b

include c
theorem Sites.gridRow (z:grid) (m:j∈kids) :
    Row x F₀ N₀ (priceAt V₀ f j) G₀ U₁ D₁ s (W) routes j:=by
  have q:=childGrid z m
  have _:=c.mem
  have h:=z.ready.bank.data j q.key
  have lo:=z.ready.bank.inside j q.key
  have hi:=z.ready.bank.space.nonzero
  have vh:=z.ready.bank.space.upper
  obtain ⟨min₀,max₀,ink⟩:=z.hooks j q.key
  have side:x.index (priceAt V₀ f j)=(w.link j).1:=h.first
  have side₂:x.index (priceAt V₀ f j+1)=(w.link j).2:=h.second
  have cover:=h.mask
  have key₀:(w.link j).1<N₀:=z.ready.bank.link j q.key
  have gate₀:=boundGrid z _ (a.mounted.st.escrow.toNetwork.stalk q.key).1
  have wide:=Nat.mul_le_mul_left (N₀) (show 64≤N₀ from hi)
  have scale:=Nat.mul_le_mul_left (N₀) lo
  rw [Nat.mul_succ] at scale
  change PortSeat.depot u.n R≤x.index (G₀+w.stalk j) at min₀
  change x.index (G₀+w.stalk j)+N₀≤PortSeat.depot u.n R+N₀*N₀ at max₀
  unfold PortSeat.depot at min₀ max₀
  have word : x.index (masks V₀ N₀ (f j)+(w.link j).1)=
      (w.sets j (w.link j).1).toNat:=h.bits _ key₀
  refine ⟨?_,side.symm ▸ key₀,?_,gate₀,?_,?_,?_,?_,?_⟩
  · unfold priceAt PortGauge.Trim.Yard.Files.slots;omega
  · unfold PortSeat.handle;omega
  · rw [cover];unfold masks;omega
  · change 49≤x.index (G₀+w.stalk j) ∧ x.index (G₀+w.stalk j)+N₀≤F₀;omega
  · change _=w.stalk j
    rw [side,side₂,cover,word,Books.stalk]
    cases w.sets j (w.link j).1 <;> rfl
  · change _=w.tip j
    rw [side,side₂,cover,word,Books.tip]
    cases w.sets j (w.link j).1 <;> rfl
  rw [cover]
  exact ⟨h.bits,ink,fun i l=>z.deep i (by rw [z.shelf];exact l),
    fun i l=>z.signed i (by rw [z.shelf];exact l)⟩

#print axioms Sites.childRun
#print axioms Rows.keep
#print axioms Sites.childrenRun
#print axioms boundGrid
#print axioms childGrid
#print axioms Sites.gridRow
end PortChart.Exit.Doorway
