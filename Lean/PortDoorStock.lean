import PortDoorMatch
import PortDoorCode
namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

open StencilPivotQueue (Pairs words copy)
variable {pairs:Pairs} {mate:Nat→Nat}
theorem assignStable (sc:Scalars P) (u:Input F P) (a:x.index 28=K)
    (b:x.index 27=K+2*pairs.length) (d:x.index 26=U)
    (hi:49≤U) (lo:U+N≤K) (p:words (PortChart.tape x) K pairs)
    (q:wired pairs N mate) :
    ∃y,Runs sc u tileAssign x y (pairs.length*(8*N+18)+1) ∧ Keep x y 10 29 U (U+N) ∧ y.index 26=U ∧
      ∀i,i<N→(x.index (U+i)=mate i+1 ∨ includes pairs i)→y.index (U+i)=mate i+1:=by
  induction pairs generalizing x K with
  | nil =>
    have stop:test x (.le 27 28):=by rw [test,a,b];simp
    refine ⟨x,(Runs.stop sc u stop seat).mono (by simp),⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩,d,?_⟩
    intro i _ h
    exact h.resolve_right (by simp[includes])
  | cons h tail ih =>
    rw [List.length_cons] at b ⊢
    have go:¬test x (.le 27 28):=by rw [test,a,b];omega
    obtain ⟨i,j⟩:=h
    obtain ⟨mi,mj,ne,fwd,bwd⟩:=q (i,j) List.mem_cons_self
    change x.index K=i ∧ x.index (K+1)=j ∧ words (PortChart.tape x) (K+2) tail at p
    obtain ⟨v,r,e,d₁,g,t,h⟩:=seatRun sc u a d hi lo p.1 p.2.1 mi mj ne
    have w:words (PortChart.tape v) (K+2) tail:=copy p.2.2 (fun l m _=>e.same l (by omega) (by omega))
    obtain ⟨y,s,f,stable,o⟩:=ih t (g.trans (by omega)) d₁ (by omega) w
      (fun k m=>q k (List.mem_cons_of_mem _ m))
    refine ⟨_,(Runs.again go r s).mono (by rw[Nat.succ_mul tail.length];omega),e.trans f,stable,?_⟩
    intro l ml h₁
    apply o _ ml
    rw [h]
    by_cases aa:l=i
    · exact .inl (by rw[ite_eq_left aa,aa,fwd])
    rw [ite_eq_right aa]
    by_cases bb:l=j
    · exact .inl (by rw[ite_eq_left bb,bb,bwd])
    rw [ite_eq_right bb]
    rcases h₁ with e₁|⟨b,hb,g⟩
    · exact .inl e₁
    rcases List.mem_cons.mp hb with rfl|v
    · exact False.elim (g.elim aa bb)
    exact .inr ⟨_,v,g⟩

theorem matchStable (sc:Scalars P) (u:Input F P) (a:x.index 28=K)
    (b:x.index 27=K+2*rs.length) (d:x.index 26=U)
    (hi:49≤U) (lo:U+N≤K) (p:words (PortChart.tape x) K pairs)
    (q:pairs.Perm (rs.map (fun i=>(i,mate i))))
    (nd:(rs++cs).Nodup) (lim:∀i∈rs++cs,i<N)
    {A₀:Nat→Nat→F} (pa:ParityNonzero.Pair A₀ rs cs mate) :
    ∃y,Runs sc u tileAssign x y (rs.length*(8*N+18)+1) ∧ Keep x y 10 29 U (U+N) ∧ y.index 26=U ∧
      ∀i∈rs++cs,y.index (U+i)=mate i+1:=by
  have g:pairs.length=rs.length:=q.length_eq.trans (List.length_map ..)
  have wire:wired pairs N mate:=by
    intro e m
    obtain ⟨i,h,rfl⟩:=List.mem_map.mp (q.mem_iff.mp m)
    obtain ⟨m₁,v,_⟩:=pa.row i h
    exact ⟨lim _ (List.mem_append_left _ h),lim _ (List.mem_append_right _ m₁),
      (List.nodup_append.mp nd).2.2 i h (mate i) m₁,rfl,v⟩
  obtain ⟨y,r,k,stable,h⟩:=assignStable sc u a (b.trans (by rw[g])) d hi lo p wire
  rw [g] at r
  refine ⟨_,r,k,stable,?_⟩
  intro i m
  refine h i (lim i m) (.inr ?_)
  rcases List.mem_append.mp m with e|e
  · exact ⟨_,q.mem_iff.mpr (List.mem_map_of_mem e),.inl rfl⟩
  obtain ⟨mi,inv⟩:=pa.col i e
  exact ⟨_,q.mem_iff.mpr (List.mem_map_of_mem mi),.inr inv.symm⟩

end PortDoorExec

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

open PortEpoch.Physical.Door (Ticket)
open PortEpoch.Later.Selection (SetDown follow)
open PortEpoch.Physical
open PortOwnerView.Arm (Stated)
open PortDoorExec (Stored Rail Raw restore restoreRun tileAssign matchingRun beginWalk beginRun release releaseRun)
open PortController (step program)
variable {ticks : List Ticket} {full:Program} {n:Nat}

open PortArm.Stack (Keep)
open PortDoorExec (More)
structure Stock (v:Ctrl F P) (A N:Nat) (q:Tiles) (r T₀:Nat):Prop where
  floor:49≤A
  size:v.index 1=N
  start:v.index 30=A
  mate:v.index 26=A+5*N
  stored:Stored v (A+6*N) r q.g q.t T₀
  path:Rail v (A+4*N) (A+5*N) N q

theorem toStock (n:64≤N) (lo:49≤A)
    (keep:Keep x y 10 29 (A+5*N) (A+6*N))
    (size:x.index 1=N) (start:x.index 30=A)
    (mat:y.index 26=A+5*N)
    (st:Stored x (A+6*N) r q.g q.t E)
    (ink:Paint q N (fun i=>x.index (A+4*N+i)))
    (partner:∀i∈q.ports,i≠q.g→y.index (A+5*N+i)=q.mate i+1):
    Stock y A N q r E:=by
  refine ⟨lo,(keep.same _ (by decide) (by omega)).trans size,
    (keep.same _ (by decide) (by omega)).trans start,mat,⟨?_,?_,?_,?_⟩,
    ink.same (fun i h=>keep.same _ (by omega) (by omega)),partner⟩
  · exact (keep.same _ (by omega) (by omega)).trans st.parent
  · exact (keep.same _ (by omega) (by omega)).trans st.gate
  · exact (keep.same _ (by omega) (by omega)).trans st.tip
  exact (keep.same _ (by omega) (by omega)).trans st.root

theorem Stock.finish (sc:Scalars P) (u:Input F P) (h:Stock x A N q r E)
    {graph:Graph Nat} (h₁:q.Layout graph) (lim:∀i∈q.ports,i<N) (len:q.run.length≤N):
    ∃y b,Runs sc u beginWalk x b (16*N+18) ∧
      Runs sc u PortDoorExec.release b y (4*N+7+(q.run.length*(8*N+23)+1)) ∧
      Keep x y 10 42 A (A+2*N) ∧ y.index 42=E ∧ Stated y A r q.g q.t (q.mate q.t) q.run:=by
  have lo:=h.floor
  obtain ⟨b,r₁,d₁⟩:=beginRun sc u h.size h.start h.mate lo h.stored
  have rail:Rail b (A+4*N) (A+5*N) N q:=
    ⟨h.path.pair.same (fun i _=>d₁.same _ (by omega)),
      fun i m l=>(d₁.same _ (by omega)).trans (h.path.mate _ m l)⟩
  obtain ⟨y,r₂,m,st⟩:=releaseRun sc u rail d₁.start h₁ lim lo (by omega) (by omega) d₁.left d₁.stem d₁.gate
  exact ⟨_,_,r₁,r₂,⟨fun _ l j=>(m.same _ (by omega) (by omega)).trans (d₁.same _ l),
    m.field.trans d₁.field,m.val.trans d₁.val,m.res.trans d₁.res⟩,
    (m.same 42 (by decide) (by omega)).trans d₁.root,st⟩
open PortDoorExec (assignStable matchStable)

#print axioms assignStable
#print axioms matchStable
#print axioms toStock
#print axioms Stock.finish
end PortChart.Exit.Doorway
