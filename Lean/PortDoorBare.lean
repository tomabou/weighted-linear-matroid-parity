import PortDoorChoice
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

theorem boundaries (i l : Nat) (h:i/2=l) : i=2*l ∨ i=2*l+1:=by omega
theorem numericMate (i l : Nat) (h:i/2=l) :
    (i=2*l ∧ ForestLine.mate i=2*l+1) ∨ (i=2*l+1 ∧ ForestLine.mate i=2*l):=by unfold ForestLine.mate;omega

include c
theorem Sites.ordinary (m:i∈L₀) (nt:i≠T) (small:(TQ).key i<grand u) :
    (TQ).key i=i/2 := by
  rcases c.classify m nt with p|⟨j,_,_,e⟩
  · exact p.2
  rw [e] at small
  exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_right _ _)) small)

theorem Sites.plain (ml:l∈(TQ).units) (lo:l<grand u) :
    (TQ).base l=2*l ∧ (TQ).port l=2*l+1 := by
  have e : (TQ).base l=2*l:=by
    change (Station.splitPool u w k routes l).stem=_
    rw [Station.splitPool,ite_eq_left lo];rfl
  obtain ⟨m,nt,f,j⟩:=c.lay.portKey ml
  have p:=c.ordinary m nt (f.symm ▸ lo)
  exact ⟨e,(boundaries _ _ (p.symm.trans f)).resolve_left (e ▸ j)⟩

theorem Sites.bare (m : i∈L₀) (nt : i≠T) (lo : (TQ).key i<grand u) :
    i∈(TQ).ports ∧ (TQ).pair i=ForestLine.mate i:= by
  have live:=c.lay.covered _ m nt
  have ⟨x,y⟩:=c.plain live lo
  have line:=numericMate _ _ (c.ordinary m nt lo).symm
  have hits:(TQ).Across i (ForestLine.mate i):=by
    rcases line with ⟨l,r⟩|⟨l,r⟩
    · have eq:=r.trans y.symm
      exact ⟨(congrArg (TQ).key eq).trans (c.lay.portKey live).2.2.1,
        live,.inl ⟨l.trans x.symm,eq⟩⟩
    have eq:=r.trans x.symm
    exact ⟨(congrArg (TQ).key eq).trans (c.lay.anchor _ live).2.2,
        live,.inr ⟨l.trans y.symm,eq⟩⟩
  have res:=c.lay.pairFacts hits
  exact ⟨res.1,res.2.2.2⟩

theorem Sites.bareWord (m : i∈L₀) (nt : i≠T) {r : Nat}
    (p:Reveal w k i r) : r=0 ↔ (TQ).key i<grand u := by
  constructor
  · intro zero
    rcases c.classify m nt with ⟨h,e⟩|⟨j,d,b,_⟩
    · rw [e];exact h.small
    have clash:=zero.symm.trans (p.hit j d b)
    exact False.elim (Nat.ne_of_lt (Nat.add_pos_left (by decide : 0<1) _) clash)
  intro small
  apply Classical.byContradiction
  intro nz
  obtain ⟨j,d,b⟩:=p.origin nz
  rw [(c.under m nt d).mpr b] at small
  exact Nat.not_lt_of_ge (Nat.le_add_right _ _) small

theorem Sites.paired (_d : Child w j k) (m:(J)∈(TQ).units) :
    (TQ).Across (w.stalk j) (pt) := by
  have key:= (c.lay.anchor _ m).2.2
  rw [c.anchor] at key
  unfold Tiles.Across
  rw [key]
  exact ⟨(c.lay.portKey m).2.2.1,m,.inl ⟨(c.anchor _).symm,rfl⟩⟩

#print axioms boundaries
#print axioms numericMate
#print axioms Sites.ordinary
#print axioms Sites.plain
#print axioms Sites.bare
#print axioms Sites.bareWord
#print axioms Sites.paired
end PortChart.Exit.Doorway
