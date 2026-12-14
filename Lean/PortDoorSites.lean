import PortDoorData
/- Logical sites exposed by a release. -/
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
structure Sites (a : RoundState sc u s w routes storage) (k : Nat) : Prop where
  mem : k∈w.cs
  pay : w.falling s.desk s.mark k=true
  door : Door a.mounted.st k (requestDoor s w storage k)
  lay : (tileRequest u s w routes storage k).Layout (w.wires s.desk)
  car : Carriers a.mounted.st k

theorem sites (old:RoundState.Release a l₀ δ u₀ d₀ k p₀) (event:RoundState.Trigger a δ)
    (same:l₀.desk=s.desk) : Sites a k :=
  let v:=layout old event same; ⟨old.mature.1,old.mature.2.1,v.1,v.2.1,v.2.2⟩

theorem realOfSmall {x y:Nat} (h : x/2<y) : x<2*y:=by omega

variable (c : Sites a k)
include c
theorem Sites.classify (m : i∈L₀) (nt : i≠T) :
    (PlainCase u w k i ∧ (TQ).key i=i/2) ∨
    ∃j,Child w j k ∧ cabin w j i=true ∧ (TQ).key i=grand u+j := by
  have h:=a.mounted.st
  obtain ⟨mi,on⟩:=c.door.reach i m
  rcases c.car i mi on nt with flat|⟨j,b⟩
  · exact .inl ⟨flat,flat.keys _ rfl⟩
  have y:=b.home _ b.owned
  have d:=h.splitCode c.mem a.even a.mounted.stock.cab.top c.car mi on nt
  rcases d with d|⟨l,d,e⟩
  · have small:=d.1
    rw [y.2.2] at small
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_right (grand u) j)) small)
  have eq := Nat.add_left_cancel (e.symm.trans y.2.2)
  exact .inr ⟨j,eq ▸ d,b.owned,y.2.2⟩

theorem Sites.real (low : i<2*grand u) : i∈ends (graph u) := by
  exact _root_.of_decide_eq_true ((raw_iff a.even i).mpr low)

theorem Sites.under (m : i∈L₀) (nt : i≠T) (d : Child w j k) :
    (TQ).key i=grand u+j ↔ cabin w j i=true := by
  rcases c.classify m nt with ⟨flat,e⟩|⟨l,f,own,e⟩
  · have lo:=flat.small
    have off:=flat.bare j (a.mounted.st.escrow.unique.mem_erase_iff.mpr ⟨d.ne,d.key⟩)
    have no:=Slice.noMark a.mounted.st d.key (c.real (i:=i) (realOfSmall lo))
    constructor
    · intro eq
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_right (grand u) j))
        (Eq.mp (congrArg (·<grand u) (e.symm.trans eq)) lo))
    intro on
    rcases cabin_iff.mp on with bad|eq
    · exact False.elim (Bool.false_ne_true (off.symm.trans bad))
    exact False.elim (no (Or.imp (fun z=>eq.trans z) (fun z=>eq.trans z)
      (PortOwnerView.direction w j)))
  constructor
  · intro key
    have id:=Nat.add_left_cancel (e.symm.trans key)
    exact id ▸ own
  intro on
  have v:=Slice.shell a.mounted.st a.mounted.stock.cab
  have eq:l=j:=by
    rcases v.comparable f.key d.key own on with x|x
    · exact ((f.direct _ d.key x d.below).resolve_right d.ne).symm
    exact (d.direct _ f.key x f.below).resolve_right f.ne
  exact eq ▸ e

theorem Sites.anchor (j : Nat) : (TQ).base (grand u+j)=w.stalk j := by
  change (splitPool u w k routes (grand u+j)).stem=_
  rw [splitPoolAt]

theorem Sites.slot (d : Child w j k) :
    (TQ).slot (grand u+j)=(L₀).filter (w.sets j) := by
  refine List.filter_congr ?_
  intro i mi
  change decide (piece (Station.splitKey u w k) (splitPool u w k routes) (T) (grand u+j) i)=_
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  change (i≠T ∧ (TQ).key i=grand u+j ∧ i≠(TQ).base (grand u+j)) ↔ _
  rw [c.anchor]
  constructor
  · rintro ⟨nt,e,ne⟩
    exact (cabin_iff.mp ((c.under mi nt d).mp e)).resolve_right ne
  intro on
  have h:=a.mounted.st
  have off : w.sets j (T)=false:=h.atTip c.mem c.pay (h.escrow.unique.mem_erase_iff.mpr ⟨d.ne,d.key⟩)
  have nt:i≠T:=fun e=>Bool.false_ne_true (off.symm.trans (e ▸ on))
  exact ⟨nt,(c.under mi nt d).mpr (cabin_iff.mpr (.inl on)),fun e=>
    Bool.false_ne_true ((h.escrow.toNetwork.stalk d.key).2.2.symm.trans (e ▸ on))⟩

#print axioms sites
#print axioms realOfSmall
#print axioms Sites.classify
#print axioms Sites.real
#print axioms Sites.under
#print axioms Sites.anchor
#print axioms Sites.slot
end PortChart.Exit.Doorway
