import PortDoorBare
import PortEpochDoorMaskView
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


def flatCell (q : Tiles) (cut : Nat) (i : Nat) : Prop :=
  i∈q.ports ∧ i≠q.t ∧ q.key i<cut

def flatWord (top : Nat) (index : Nat → Nat) (B C i : Nat) :=
  if i<top ∧ index (B+i)≠0 ∧ index (C+i)=0 then ForestLine.mate i+1 else 0

include c

theorem Sites.flatYes (lim:i<N) (mask:Mask x B N u w k (L₀))
    (see:Reveal w k i (x.index (C+i))) :
    (i<2*grand u ∧ x.index (B+i)≠0 ∧ x.index (C+i)=0) ↔ flatCell (TQ) (grand u) i := by
  constructor
  · rintro ⟨l,m,f⟩
    have live:=((mask i lim).mp m).1
    have nt:i≠T:=by
      intro eq
      exact Slice.noMark a.mounted.st c.mem (c.real l)
        (Or.imp (fun z=>eq.trans z) (fun z=>eq.trans z) (Slice.innerTip (w:=w) (j:=k)))
    have lo:=(c.bareWord live nt see).mp f
    exact ⟨(c.bare live nt lo).1,nt,lo⟩
  rintro ⟨m,n,l⟩
  have live:=(Tiles.listed.mp m).1
  have low:=realOfSmall (Eq.mp (congrArg (·<grand u) (c.ordinary live n l)) l)
  exact ⟨low,(mask i lim).mpr ⟨live,.inl low⟩,(c.bareWord live n see).mpr l⟩

theorem Sites.rawList (d:Child w j k) (lim:2*grand u≤N)
    (mask:Mask x B N u w k (L₀)) :
    Slice.reals u w j (sub) = (List.range (2*grand u)).filter
      (fun i => decide (x.index (B+i)≠0) && w.sets j i) := by
  rw [Slice.reals,graph,fullLabels u a.even,←totalColumns u a.even]
  apply List.filter_congr
  intro i mi
  have low:=List.mem_range.mp mi
  have no:=Slice.noMark a.mounted.st d.key (c.real low)
  have ne:i≠w.stalk j:=by
    intro eq
    exact no (Or.imp (fun z=>eq.trans z) (fun z=>eq.trans z) (PortOwnerView.direction w j))
  have same: x.index (B+i)≠0 ↔ i∈L₀:=
    ⟨fun h=>((mask i (Nat.lt_of_lt_of_le low lim)).mp h).1,
    fun h=>(mask i (Nat.lt_of_lt_of_le low lim)).mpr ⟨h,.inl low⟩⟩
  simp [List.mem_cons,ne,same]

theorem Sites.pickWord (d:Child w j k) (lim:w.stalk j<N)
    (mask:Mask x B N u w k (L₀)) :
    x.index (B+w.stalk j)≠0 ↔ (J)∈(TQ).units := by
  rw [mask _ lim,c.selected d]
  exact ⟨And.left,fun h=>⟨h,.inr (.inr ⟨j,d,PortOwnerView.direction w j⟩)⟩⟩

#print axioms Sites.flatYes
#print axioms Sites.rawList
#print axioms Sites.pickWord
end PortChart.Exit.Doorway
