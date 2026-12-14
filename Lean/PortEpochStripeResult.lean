import PortEpochStripeSetup
/-! Once after compact restart, before another strict or same-clock pass.
The total cost is at most quadratic in N. No assumption that the input
order is numerically sorted, or that all dormant names are in real slots. -/

namespace PortStrips.Restart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank)
open PeelArray (Block)
open PortGauge.Form (Raw)
open PortChart.Replay (many manyRun hop Untouched)
open PortController (span)
open PortEpoch.Physical.Reader (shift)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k r N n A B T R g q p X Y V d : Nat} {xs ys zs : List Nat} {a : Desk F P}


open PortGauge.Trim (Region)
open PortGauge.Trim.Yard (Fenced)
open PortGauge.Trim.Pack (Head anchorsRun measureRun)
open PortGauge.Reroll (control controlFloor)
open PortChart.Exit (Harvest)
open PortSeat (Restocked compact)
open FiveBound (width)
variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
  {h : Harvest F P} {d₀ : PortPivot.Bid} {p₀ : Region}

theorem budget (pos : 0<n) :
    556*physical n+95+4*bandFee (physical n) ≤
      1500*(physical n*(physical n*width n)) := by
  have q:1≤physical n:=by unfold physical;omega
  have a:=Nat.mul_le_mul_left (physical n) q
  have w:=Nat.mul_le_mul_left (physical n*physical n) (show 1≤width n from FiveBound.width_pos pos)
  rw [Nat.mul_one] at a w
  rw [←Nat.mul_assoc (physical n) (physical n) (width n)]
  unfold bandFee
  rw [Nat.mul_assoc 9]
  omega

theorem rebuildRun (sc : Scalars P) (legal : u.Legal) (wide : 128≤header t)
    (region : Fenced t u R h.board p₀)
    (e : Restocked sc t u d₀ R h p₀ routes storage z x) :
    ∃y,Runs sc u (rebuild t) x y (1500*(physical u.n*(physical u.n*width u.n))) ∧
      Frame u.n R x y ∧ Board t u R (compact u h routes).desk y := by
  obtain ⟨v,r,f,g⟩:=openRun sc legal wide region e
  obtain ⟨_,b,_⟩:=e.journey
  obtain ⟨_,a,_⟩:=b.trace
  obtain ⟨y,s,m,c⟩:=fourRun g a.renewed.ready.force e.current.plan.space.even
  have q : Frame u.n R x v:=⟨fun i l _=>f.same i (by omega),f.field,f.val,f.res⟩
  exact ⟨_,(r.seq s).mono (budget g.setup.pos),q.link m,c⟩

#print axioms rebuildRun
end PortStrips.Restart

