import BoardGaugeNested
/-! The ordinary pair digit equation only uses DF1, not strictness of every ledger entry. -/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
open PortController
variable {δ : Lex P} 
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

open Reopen.Gauge (Settled ancestorPay start place exposed)
open Reopen (H cabin headKey)
open ParityShieldPort (depth)
open ForestChain
open ForestLine (coeff)
variable {z x : Nat}

open ParityPriceRead (Enc)
open ParityGrowth (sign)
open ParityDefect (single)
open ParityPivotDual (col)
open SinglePortStart
include h

theorem bareBit (m : i∈ends (graph u)) : i∈s.desk.shelf.rows ↔ i∈s.desk.shelf.B := by
  have table := h.armed.ready.table
  have active := h.armed.ready.side
  have eq := h.escrow.toNetwork.flag table active m
  rw [rowBit active (Desk.realAxis (table.part.subset m)),←eq,decide_eq_true_eq]

theorem ordinaryFee (even : u.m%2=0) (m : i/2 < grand u)
    (idle : single s.desk.shelf.B (ParityCode.pair (i/2))=false) :
    Enc sc (w.p i+w.p (ForestLine.mate i))
      (ParityRoute.code (ParityGrowth.digit (i/2) (coeff s.desk.shelf.B (i/2))) (List.range (grand u))) := by
  let k := i/2
  have digitEq : ParityRoute.code (ParityGrowth.digit k (coeff s.desk.shelf.B k))
      (List.range (grand u)) = coeff s.desk.shelf.B k * 32^k := by
    rw [List.range_eq_range']
    have hCode := ParityPriceDigits.digit k _ 0 (coeff s.desk.shelf.B k) m
    simp only [Nat.zero_add] at hCode
    exact hCode
  have mm : ParityCode.pair k∈graph u := PortLaunch.fullPair even m
  have p := h.escrow.ff _ mm
  obtain ⟨l,r⟩ := bothEnds mm
  simp only [col,h.bareBit l,h.bareBit r] at p
  have q : 2*k ∈ s.desk.shelf.B ↔ 2*k+1 ∈ s.desk.shelf.B := by
    unfold k
    by_cases h : 2*(i/2)∈s.desk.shelf.B <;> by_cases z : 2*(i/2)+1∈s.desk.shelf.B <;>
      simp [ParityDefect.single,ParityCode.pair,h,z] at idle ⊢
  have total : w.p i+w.p (ForestLine.mate i) = w.p (2*k)+w.p (2*k+1) := by
    have loc : (i=2*k ∧ ForestLine.mate i=2*k+1) ∨ (i=2*k+1 ∧ ForestLine.mate i=2*k) := by
      unfold k ForestLine.mate;omega
    rcases loc with ⟨e,f⟩|⟨e,f⟩
    · rw [f,e]
    rw [f,e,AddCommMonoid.add_comm]
  rw [total,digitEq,Enc,ForestLine.coeff,sign,IntModule.mul_zsmul]
  change (if 2*k∈s.desk.shelf.B then -w.p (2*k) else w.p (2*k))+
    (if 2*k+1∈s.desk.shelf.B then -w.p (2*k+1) else w.p (2*k+1))=tagged sc u (ParityCode.pair k) at p
  have qr : (tagged sc u (ParityCode.pair k)).aux = tag sc k := by
    simp only [tagged,ParityCode.pair,show 2*k/2=k by omega]
  by_cases h : 2*k∈s.desk.shelf.B
  · rw [ite_eq_left h,ite_eq_left (q.mp h)] at p
    rw [ite_eq_left h]
    have e : w.p (2*k)+w.p (2*k+1)= -tagged sc u (ParityCode.pair k) := by grind
    rw [e]
    change -(tagged sc u (ParityCode.pair k)).aux + -(tagged sc u (ParityCode.pair k)).aux =
      ((2:Int)*(-1)) • tag sc k
    grind
  rw [ite_eq_right h,ite_eq_right (fun z=>h (q.mpr z))] at p
  rw [ite_eq_right h,p]
  change (tagged sc u (ParityCode.pair k)).aux + (tagged sc u (ParityCode.pair k)).aux =
      ((2:Int)*1) • tag sc k
  grind

#print axioms bareBit
#print axioms ordinaryFee
end PortChart.Exit.Station
