import BoardPageCopyWire
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
open ParityShieldPort (depth)
namespace Boundary
variable {b : Proposal F (Lex P)} {v : Nat→Lex P} {M : Nat→Nat→F}
  {side : Bool} {o : Option Nat}
  (a : h.Contact sc u) (pkt : Packet h.board M v)
  (z : Origin h.board side i x o)



variable (mk : k∈h.board.new)
  (ext : h.board.zones k (copies h.board side k)=false)
local notation "B" => h.board
local notation "D" => copies h.board side k
local notation "T" => copies h.board (!side) k
local notation "depth₀" => depth h.board.zones h.board.p h.board.cs

include a mk ext
theorem headMark : (B).zones k (T)=true := by
  have q := foldSide a.annotation mk side
  cases e : (B).zones k (T)
  · exact False.elim (q (ext.trans e.symm))
  rfl

theorem tipSub (on : (B).zones k i=true) :
    ∀l∈(B).cs,(B).zones l (T)=true → (B).zones l i=true := by
  intro l ml yes
  by_cases eq : k=l
  · subst l;exact on
  have hat := headMark a mk ext
  have sub := (twoSame a.annotation mk ml eq side).trans yes
  rcases a.annotation.scan.lam _ (ports a.annotation mk).mem _ ml with L|L|L
  · exact L i on
  · exact False.elim (Bool.false_ne_true (ext.symm.trans (L _ sub)))
  exact False.elim (Bool.false_ne_true ((L _ hat).symm.trans yes))

theorem budSub (on : (B).zones k i=true) :
    ∀l∈(B).cs,(B).zones l (D)=true → (B).zones l i=true := by
  intro l ml yes
  have diff : k≠l := by
    rintro rfl
    exact Bool.false_ne_true (ext.symm.trans yes)
  exact tipSub a mk ext on _ ml ((twoSame a.annotation mk ml diff side).symm.trans yes)

theorem tipDist (on : (B).zones k i=true) :
    (B).amount i (T)=depth₀ i-depth₀ (T) := by
  rw [Proposal.amount,ParityTight.sep_symm,ParityShieldPort.diff (tipSub a mk ext on)]

theorem budDist (on : (B).zones k i=true) (off : (B).zones k j=false) :
    (B).amount i j = depth₀ i-depth₀ (D)+(B).amount (D) j := by
  have t := headMark a mk ext
  have along (l : Nat) (ml : l∈(B).cs) (dlt : (B).zones l i≠(B).zones l (D)) :
      (B).zones l (D)=(B).zones l j := by
    have lo : (B).zones l (D)=false :=
      Bool.eq_false_iff.mpr (fun yes=>dlt ((budSub a mk ext on _ ml yes).trans yes.symm))
    have hi : (B).zones l i=true := by
      cases e : (B).zones l i
      · exact False.elim (dlt (e.trans lo.symm))
      rfl
    by_cases same : k=l
    · subst l;exact ext.trans off.symm
    rcases a.annotation.scan.lam _ (ports a.annotation mk).mem _ ml with L|L|L
    · exact False.elim (dlt (hi.trans ((twoSame a.annotation mk ml same side).trans (L _ t)).symm))
    · exact lo.trans (Bool.eq_false_iff.mpr (fun yes=>Bool.false_ne_true
        (off.symm.trans (L _ yes)))).symm
    exact False.elim (Bool.false_ne_true ((L i on).symm.trans hi))
  rw [←ParityShieldPort.diff (budSub a mk ext on)]
  unfold Proposal.amount
  suffices ∀L,L⊆(B).cs→sep (B).zones (B).p L i j=
      sep (B).zones (B).p L (D) i+sep (B).zones (B).p L (D) j from this _ (fun _ m=>m)
  intro L
  induction L with
  | nil => intro;rw [sep,sep,sep,AddCommMonoid.add_zero]
  | cons l L ih =>
    intro sub
    have y := along l (sub List.mem_cons_self)
    rw [sep,sep,sep,ih (fun _ m=>sub (List.mem_cons_of_mem _ m))]
    grind only

include pkt
theorem budHeight :
    v (D) - depth₀ (D) = H h.ledger (shadow (B) side k) := by
  have c := shadowSite a mk ext
  have yes := (h.ledger.oldZone (a:=h.front.desk) (a.onShelf c.1) k).trans c.2.1
  exact baseHeight a pkt (.copy mk) (budSub a mk ext yes)

omit ext in
theorem pairCharge :
    v ((B).active k).row+v ((B).active k).col= -(B).p k := by
  let p := (B).active k
  let x := src (B) k
  let y := (B).matching x
  have left : v p.row=(B).amount p.row x-(B).a x := copyFees a pkt mk false
  have right : v p.col=(B).amount p.col y-(B).a y := copyFees a pkt mk true
  have rev : (B).amount p.row x=(B).amount x p.row := ParityTight.sep_symm _ _ _ _ _
  have cen : (B).amount p.row p.col=(B).p k := a.annotation.fee (ports a.annotation mk).mem
  have tags : p.mark x=true ∧ p.mark y=false := a.annotation.schedule.cross _ (current mk)
  have whole : (B).amount x y=(B).a x+(B).a y := endpoints a mk
  have splitpay : (B).amount x y=(B).amount x p.row+(B).amount p.row p.col+(B).amount p.col y :=
    ParityGateGeo.split (B).p (geom a.annotation.scan.lam (ports a.annotation mk))
      (shape (ports a.annotation mk)) tags.1 tags.2
  change v p.row+v p.col= -(B).p k
  grind only

theorem armPrice :
    v (D)+v (T)= -(B).p k ∧ depth₀ (T)=depth₀ (D)+(B).p k := by
  have charge := pairCharge a pkt mk
  have own := a.annotation.fee (ports a.annotation mk).mem
  have t := headMark a mk ext
  have span : (B).amount (D) (T)=(B).p k := by
    cases side
    · exact own
    exact (ParityTight.sep_symm _ _ _ _ _).trans own
  constructor
  · cases side
    · exact charge
    exact (AddCommMonoid.add_comm _ _).trans charge
  rw [Proposal.amount,ParityShieldPort.diff (budSub a mk ext t)] at span
  grind only

#print axioms budDist
#print axioms tipDist
#print axioms budHeight

end Boundary


#print axioms Boundary.armPrice
end PortChart.Exit
