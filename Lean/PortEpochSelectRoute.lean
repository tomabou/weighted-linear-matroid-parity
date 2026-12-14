import PortEpochSelectPC
/-! Set the branch sentinels explicitly; retain the labels and the resident
directory across all four-way outcomes. -/

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}
inductive Route (a : Desk F P) (quiet pi pp cross : Nat) (x : Ctrl F P) : Prop
| closed : a.meet=none → a.discover=none → x.pc=quiet → Route a quiet pi pp cross x
| rise {i j : Nat} : a.meet=none → a.discover=some (i,j) → PortClockShift.pair x=(i,j) →
    x.pc=pi → Route a quiet pi pp cross x
| joinAt {i j : Nat} : a.meet=some (i,j) → PortClockShift.pair x=(i,j) →
    a.ancestorAt i=a.ancestorAt j → x.pc=pp → Route a quiet pi pp cross x
| augment {i j : Nat} : a.meet=some (i,j) → PortClockShift.pair x=(i,j) →
    a.ancestorAt i≠a.ancestorAt j → x.pc=cross → Route a quiet pi pp cross x

def fee (t : Table) (n : Nat) := 330*physical n*packet t n+446*physical n+90
def margin (t : Table) := 330*PortScanTariff.unit t+1000

theorem fund (t : Table) (pos:0<n) :
    fee t n≤margin t*(physical n*width n) := by
  have hi:=Nat.mul_le_mul_left (330*physical n) (PortScanTariff.bound t pos)
  have low:physical n≤physical n*width n:=Nat.le_mul_of_pos_right _ (FiveBound.width_pos pos)
  have plenty:64≤physical n:=by unfold physical;omega
  have eq:330*physical n*(PortScanTariff.unit t*width n)=330*PortScanTariff.unit t*(physical n*width n):=by
    ac_rfl
  rw [eq] at hi
  unfold fee margin
  rw [Nat.add_mul];omega

theorem once (t:Table) (pos:0<n) :
    fee t n≤margin t*PortEpoch.mass n := by
  have h:0<physical n:=by unfold physical;omega
  exact Nat.le_trans (fund t pos) (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h))

theorem headRun (g: Awake t sc u V x) (wide:128≤header t) :
    ∃y,Runs sc u (headCode t) x y (330*physical u.n*packet t u.n+2) ∧
      Frame t u g.R x y ∧ Decision g.X.line.desk y ∧ y.index 10=0 ∧ y.index 11=1 := by
  obtain ⟨z,c,f,d⟩:=chooseRun g wide
  let y:=setI (setI z 10 0) 11 1
  have run:Runs sc u (block [.lit 10 0,.lit 11 1]) z y 2:=straight sc u z _
  have h:Frame t u g.R z y:=Frame.fixed wide (g.file.plan.geo wide).2.2.2
    (fun _ _=>(set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))) rfl rfl rfl
  refine ⟨y,c.seq run,f.join h,?_,rfl,rfl⟩
  cases d with
  | quiet m n e => exact .quiet m n e
  | pi m n p e => exact .pi m n p e
  | pp m p e => exact .pp m p e

theorem tailRun (g: Awake t sc u V x) (wide:128≤header t)
    (pair : PortClockShift.pair x=(i,j)) (hit : g.X.line.desk.meet=some (i,j)) :
    ∃ y, Runs sc u (tailCode t) x y (446*physical u.n+82) ∧
      Frame t u g.R x y ∧ PortClockShift.pair y=(i,j) ∧
      (test y (.le 18 10) ↔ g.X.line.desk.ancestorAt i≠g.X.line.desk.ancestorAt j) := by
  obtain ⟨z,c,f,d,e⟩:=rootRun g wide pair hit
  let y:=setI z 10 0
  have run:Runs sc u (block [.lit 10 0]) z y 1:=straight sc u z _
  have h:Frame t u g.R z y:=Frame.fixed wide (g.file.plan.geo wide).2.2.2
    (fun _ _=>set_ne _ _ (by omega)) rfl rfl rfl
  refine ⟨y,c.seq run,f.join h,d,?_⟩
  change z.index 18≤0 ↔ _
  rw [e];split <;> omega

#print axioms fund
#print axioms tailRun
end PortEpoch.Later.Selection
