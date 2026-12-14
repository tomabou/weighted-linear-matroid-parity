import PortDoorPrice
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

def opens (j t g i : Nat) (w : Books P) (L : List Nat) (routes : Nat→List Nat) :=
  if w.sets j g then i=g else w.sets j i=true ∧ (i=t ∨ i∈routes j) ∧
    H w i=H w t+price w.p L

include c
theorem Sites.selected (d : Child w j k) : (J)∈(TQ).units ↔ w.stalk j∈L₀ := by
  constructor
  · intro m
    have p:=(c.lay.anchor _ m).1
    rw [c.anchor] at p
    exact p
  intro live
  have diff : w.stalk j≠T:=by
    intro eq
    have hit:=Slice.oneMark a.mounted.st d.key c.mem
      (PortOwnerView.direction w j)
      (Or.imp (fun v=>eq.trans v) (fun v=>eq.trans v) (Slice.innerTip (w:=w) (j:=k)))
    exact d.ne hit
  have e:=(c.under live diff d).mpr (cabin_iff.mpr (.inr rfl))
  exact e ▸ c.lay.covered _ live diff

theorem Sites.choose (d : Child w j k) (m : (J)∈(TQ).units) :
    opens j (w.tip j) (Y) i (W) (Slice.reals u w j (sub)) routes ↔ i=(pt) := by
  have m₀:=c.slot d
  have atP:=(c.lay.point m).1
  rw [m₀] at atP
  have on:=(List.mem_filter.mp atP).2
  unfold opens
  change (if w.sets j (Y) then i=(Y) else w.sets j i=true ∧ _) ↔ _
  split
  next yes =>
    have slot:(Y)∈(TQ).slot (J):=by
      rw [m₀]
      exact List.mem_filter.mpr ⟨c.lay.gate,yes⟩
    exact Iff.of_eq (congrArg (i=·) (c.lay.sole m slot (.inl rfl)))
  next no =>
    have eq:=c.bill (δ:=δ) d m
    have off:=Bool.eq_false_iff.mpr no
    have ck:=c.candidate d m off
    constructor
    · rintro ⟨on',eligible,due⟩
      have one:=(c.phase (δ:=δ) d on).2
      have two:=(c.phase (δ:=δ) d on').2
      apply Slice.byHeight (Slice.docket a.mounted.st a.mounted.stock.cab) d.key
        (a.folios.stored j d.key) eligible ck
      grind only
    rintro rfl
    exact ⟨on,ck,by grind only⟩

#print axioms Sites.selected
#print axioms Sites.choose
end PortChart.Exit.Doorway
