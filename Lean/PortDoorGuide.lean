import PortDoorJudge
import PortDoorDriver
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

/-- The only shared memory written in the child loop is a single N-word mate strip. -/
structure Wash (A N : Nat) (x y : Ctrl F P) : Prop where
  same : ∀i,fixed i→i≠25→i<A∨A+N≤i→y.index i=x.index i
  val : ∀i,i<12∨13<i→y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem Wash.sameLow (p:Wash A N x y) (hi:49≤A) (i:Nat) (h:fixed i)
    (lo:i<49) (off:i≠25) : y.index i=x.index i:=p.same _ h off (.inl (by omega))

theorem Wash.read (p:Wash A N x y) (i:Nat) (safe:49≤i ∧ i<A) :
    y.index i=x.index i:=p.same _ (by unfold fixed;omega) (by omega) (.inl safe.2)

theorem Wash.key (p:Wash A N x y) (i:Nat) (lo:49≤i):
    PortDeadlineMerge.key y i=PortDeadlineMerge.key x i:=by
  unfold PortDeadlineMerge.key
  rw [p.val i (by omega),p.val (i+1) (by omega)]

theorem Wash.trans (p:Wash A N x y) (q:Wash A N y z) : Wash A N x z :=
  ⟨fun i m h b=>(q.same i m h b).trans (p.same i m h b),
   fun i m=>(q.val i m).trans (p.val i m),q.field.trans p.field,q.res.trans p.res⟩

theorem Wash.soft (A N : Nat) (p:Soft x y) : Wash A N x y :=
  ⟨fun _ m _ _=>p.same _ m,fun i _=>congrFun p.val i,p.field,p.res⟩

theorem Wash.mask (p:Wash A N x y) (m:Mask x B N u w k L) (low:49≤B) (hi:B+N≤A) :
    Mask y B N u w k L := by
  intro i small
  rw [p.read _ (by omega),m i small]

theorem Wash.data (p:Wash A N x y) (m:Data x M S U D s w routes N j)
    (mm:49≤M) (ml:M+N≤A) (ss:49≤S) (sl:S+N≤A) (uu:49≤U) (dd:49≤D) :
    Data y M S U D s w routes N j :=
  ⟨fun i h=>(p.read _ (by omega)).trans (m.mask i h),
    fun i h l=>(p.read _ (by omega)).trans (m.ink i h l),
    fun i h=>(p.key _ (by omega)).trans (m.height i h),
    fun i h=>(p.key _ (by omega)).trans (m.cost i h)⟩

/-- A child descriptor, including the route address recovered via its bud. -/
structure Row (x:Ctrl F P) (A N I G U D:Nat) (s:Frontline F P) (w:Books P)
    (routes:Nat→List Nat) (j:Nat) : Prop where
  safe:49≤I ∧ I+3<A
  link:x.index I<N
  table:49≤G ∧ G+N≤A
  bud:w.stalk j<N
  low:49≤x.index (I+3) ∧ x.index (I+3)+N≤A
  high:49≤x.index (G+w.stalk j) ∧ x.index (G+w.stalk j)+N≤A
  right:(if x.index (x.index (I+3)+x.index I)=0 then x.index I else x.index (I+1))=w.stalk j
  left:(if x.index (x.index (I+3)+x.index I)=0 then x.index (I+1) else x.index I)=w.tip j
  data:Data x (x.index (I+3)) (x.index (G+w.stalk j)) U D s w routes N j

theorem Row.move (r:Row x A N I G U D s w routes j) (p:Wash A N x y) (uu:49≤U) (dd:49≤D):
    Row y A N I G U D s w routes j:=by
  have a:=r.safe
  have b:=r.table
  have v:=r.low
  have h:=r.bud
  have l:=r.link
  have e:=p.read (I+3) (by omega)
  have f:=p.read (G+w.stalk j) (by omega)
  have g:=p.read I (by omega)
  have j₁:=p.read (I+1) (by omega)
  have z:=p.read (x.index (I+3)+x.index I) (by omega)
  refine ⟨a,g.symm ▸ l,b,h,?_,?_,?_,?_,?_⟩
  · rw [e];exact r.low
  · rw [f];exact r.high
  · rw [e,g,z,j₁];exact r.right
  · rw [e,g,z,j₁];exact r.left
  rw [e,f]
  exact p.data r.data v.1 v.2 r.high.1 r.high.2 uu dd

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

structure Track (x:Ctrl F P) (B A G U D N stop g count : Nat) : Prop where
  size:x.index 1=N
  last:x.index 24=stop
  address:x.index 26=A
  meter:x.index 27=U
  gate:x.index 33=g
  top:x.index 35=count
  signed:x.index 38=D
  table:x.index 40=G
  bits:x.index 41=B
  safe:49≤B ∧ B+N≤A ∧ 49≤U ∧ 49≤D

theorem Track.keep (h:Track x B A G U D N E g l) (p:Wash A N x y) :
    Track y B A G U D N E g l :=by
  have hi:49≤A:=by have:=h.safe;omega
  have eq (i) (a:fixed i) (b:i<49) (c:i≠25):=p.sameLow hi i a b c
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,h.safe⟩
  all_goals rw [eq _ (by unfold fixed;omega) (by decide) (by decide)]
  all_goals first | exact h.size | exact h.last | exact h.address | exact h.meter | exact h.gate | exact h.top | exact h.signed | exact h.table | exact h.bits

def indicate := fork (.le 14 10) (block []) (direct ;;ₚ join)
def child := (attach ;;ₚ indicate) ;;ₚ block [.inc 25]

include c

theorem Sites.indicated
    (d:Child w j k)
    (m:(J)∈(TQ).units)
    (lim:2*grand u≤N) (bd:∀i∈s.desk.shelf.axes,i<N)
    (ms:Mask x B N u w k (L₀))
    (p:Track x B A G U D N E (Y) (2*grand u))
    (r:Row x A N I G U D s (W) routes j)
    (entry:Entry x B D U N (x.index (I+3)) (x.index (G+w.stalk j)) (Y) (w.tip j) (2*grand u))
    (bud:x.index 29=w.stalk j)
    (old:marks (fun i=>x.index (A+i)) (TQ) (grand u) js N) :
    ∃y,Runs sc u (direct ;;ₚ join) x y (56*N+43) ∧ Wash A N x y ∧
      y.index 25=x.index 25 ∧ marks (fun i=>y.index (A+i)) (TQ) (grand u) (j::js) N :=by
  obtain ⟨bb,aa,uu,dd⟩:=p.safe
  obtain ⟨v,q,f,e⟩:=c.runDirect d m entry lim bd ms r.data bb r.low.1 r.high.1 uu dd
  have live := (slice a.toRoundInvariant c.mem c.pay).axis
  have target:=bd _ (live (c.lay.portKey m).1)
  have apart:= (c.lay.pairFacts (c.paired d m)).2.2.1
  obtain ⟨z,g,l,out⟩:=joinRun sc u ((f.same 26 (by decide)).trans p.address)
    ((f.same 29 (by decide)).trans bud) e (by omega) r.bud target apart
  refine ⟨_,(q.seq g).mono (by omega),⟨?_,?_,l.field.trans f.field,l.res.trans f.res⟩,
    (l.same _ (by decide) (by omega)).trans (f.same _ (by decide)),c.add d m old ?_⟩
  · intro i h _ t
    unfold fixed at h
    exact (l.same i (by omega) t).trans (f.same i (by omega))
  · intro i h;exact (congrFun l.val i).trans (f.val i h)
  intro i _
  rw [out,f.same _ (by omega)]

theorem Sites.tested
    (d:Child w j k)
    (lim:2*grand u≤N) (bd:∀i∈s.desk.shelf.axes,i<N)
    (ms:Mask x B N u w k (L₀))
    (p:Track x B A G U D N E (Y) (2*grand u))
    (r:Row x A N I G U D s (W) routes j)
    (entry:Entry x B D U N (x.index (I+3)) (x.index (G+w.stalk j)) (Y) (w.tip j) (2*grand u))
    (bud:x.index 29=w.stalk j) (zero:x.index 10=0) (flag:x.index 14=x.index (B+w.stalk j))
    (old:marks (fun i=>x.index (A+i)) (TQ) (grand u) js N) :
    ∃y,Runs sc u indicate x y (56*N+45) ∧ Wash A N x y ∧
      y.index 25=x.index 25 ∧ marks (fun i=>y.index (A+i)) (TQ) (grand u) (j::js) N :=by
  by_cases m:(J)∈(TQ).units
  · have g:¬test x (.le 14 10):=by
      have:= (c.pickWord d r.bud ms).mpr m
      rw [test,flag,zero];omega
    obtain ⟨y,q,f,e,l⟩:=c.indicated d m lim bd ms p r entry bud old
    exact ⟨_,(Runs.no g q (block [])).mono (by omega),f,e,l⟩
  have g:test x (.le 14 10):=by
    have:= mt (c.pickWord d r.bud ms).mp m
    rw [test,flag,zero];omega
  exact ⟨_,(Runs.yes g (straight sc u x []) (direct ;;ₚ join)).mono
    (by change 0+1≤_;omega),⟨fun _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩,rfl,c.skip d m old⟩

#print axioms Wash.sameLow
#print axioms Wash.read
#print axioms Wash.key
#print axioms Wash.trans
#print axioms Wash.soft
#print axioms Wash.mask
#print axioms Wash.data
#print axioms Row.move
#print axioms Track.keep
#print axioms Sites.indicated
#print axioms Sites.tested
end PortChart.Exit.Doorway
