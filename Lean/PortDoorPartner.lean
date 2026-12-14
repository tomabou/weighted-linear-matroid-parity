import PortDoorRaster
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


def exposed (q : Tiles) (g : Nat) (js : List Nat) (i : Nat) :=
  i∈q.ports ∧ i≠q.t ∧ (q.key i<g ∨ ∃j∈js, q.key i=g+j)

def marks (m : Nat→Nat) (q : Tiles) (g : Nat) (js : List Nat) (N : Nat) :=
  ∀i,i<N→(m i≠0 ↔ exposed q g js i) ∧ (m i≠0 → m i=q.pair i+1)

variable {f f' : Nat→Nat} {js : List Nat}

include c

theorem Sites.initial (mask:Mask x B N u w k (L₀))
    (cover:∀i,i<N→Reveal w k i (x.index (C+i))) :
    marks (flatWord (2*grand u) x.index B C) (TQ) (grand u) [] N := by
  intro i hi
  have iff:=c.flatYes hi mask (cover _ hi)
  unfold flatWord
  split
  next p =>
    have h:=iff.mp p
    have e:=(c.bare (Tiles.listed.mp h.1).1 h.2.1 h.2.2).2
    exact ⟨Iff.intro (fun _=>⟨h.1,h.2.1,.inl h.2.2⟩) (fun _=>by omega),fun _=>by rw [e]⟩
  next p =>
    have no:=mt iff.mpr p
    simp only [exposed, List.not_mem_nil, false_and, exists_false, or_false]
    exact ⟨Iff.intro (fun h=>False.elim (h rfl)) (fun h=>False.elim (no h)),fun h=>False.elim (h rfl)⟩

theorem Sites.extend (d:Child w j k) :
    exposed (TQ) (grand u) (j::js) i ↔ exposed (TQ) (grand u) js i ∨
       ((J)∈(TQ).units ∧ (i=w.stalk j ∨ i=(pt))) := by
  constructor
  · rintro ⟨a₁,b,r|⟨l,m,n⟩⟩
    · exact .inl ⟨a₁,b,.inl r⟩
    rcases List.mem_cons.mp m with rfl|m
    · have v:=Tiles.listed.mp a₁
      have key:=c.lay.covered i v.1 b
      rw [n] at key
      have e:=v.2.resolve_left b
      rw [n,c.anchor] at e
      exact .inr ⟨key,e⟩
    exact .inl ⟨a₁,b,.inr ⟨_,m,n⟩⟩
  rintro (⟨a₁,b,r|⟨l,m,n⟩⟩|⟨live,who⟩)
  · exact ⟨a₁,b,.inl r⟩
  · exact ⟨a₁,b,.inr ⟨_,List.mem_cons_of_mem _ m,n⟩⟩
  have p:=c.paired d live
  rcases who with rfl|rfl
  · have h:=c.lay.pairFacts p
    have key:=(c.lay.anchor _ live).2.2
    rw [c.anchor] at key
    exact ⟨h.1,h.2.1,.inr ⟨_,List.mem_cons_self,key⟩⟩
  have h:=c.lay.pairFacts p.swap
  exact ⟨h.1,h.2.1,.inr ⟨_,List.mem_cons_self,(c.lay.portKey live).2.2.1⟩⟩

theorem Sites.skip (d:Child w j k) (m:(J)∉(TQ).units)
    (old:marks f (TQ) (grand u) js N) :
    marks f (TQ) (grand u) (j::js) N := by
  intro i hi
  simpa only [c.extend d,m,false_and, or_false] using! old i hi

theorem Sites.add (d:Child w j k) (m:(J)∈(TQ).units)
    (old:marks f (TQ) (grand u) js N)
    (new:∀i,i<N→f' i=if i=w.stalk j then (pt)+1 else if i=(pt) then w.stalk j+1 else f i) :
    marks f' (TQ) (grand u) (j::js) N := by
  intro i hi
  rw [new i hi,c.extend d]
  have p:=c.paired d m
  split
  next u =>
    rw [u,(c.lay.pairFacts p).2.2.2]
    simp [m]
  split
  next v =>
    rw [v,(c.lay.pairFacts p.swap).2.2.2]
    simp [m]
  next e y =>
    simpa only [e,y, or_false,and_false] using! old i hi

theorem Sites.done (all:∀j,Child w j k→j∈js)
    (old:marks f (TQ) (grand u) js N) (hi:i<N) :
    (f i≠0 ↔ i∈(TQ).ports ∧ i≠(TQ).t) ∧ (f i≠0 → f i=(TQ).pair i+1) := by
  refine ⟨(old i hi).1.trans ⟨fun e=>⟨e.1,e.2.1⟩,?_⟩,(old i hi).2⟩
  rintro ⟨mi,nt⟩
  refine ⟨mi,nt,?_⟩
  rcases c.classify (Tiles.listed.mp mi).1 nt with ⟨p,e⟩ | ⟨j,d,_,e⟩
  · rw [e]
    exact .inl p.small
  exact .inr ⟨j,all _ d,e⟩

#print axioms Sites.initial
#print axioms Sites.extend
#print axioms Sites.skip
#print axioms Sites.add
#print axioms Sites.done
end PortChart.Exit.Doorway
