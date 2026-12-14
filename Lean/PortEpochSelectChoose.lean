import PortEpochSelectColor
import PortEpochSelectResume
/-! One constant controller, with literal branch code and typed parent
preservation. The order is the desk's order, including all dummy labels. -/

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

open PortOrder (contact Branch)
open PortClockShift (Stable)
open PortClip (capture)


inductive Decision (a : Desk F P) (x : Ctrl F P) : Prop
| quiet : a.meet=none → a.discover=none → x.index 25=0 → Decision a x
| pi {i j : Nat} : a.meet=none → a.discover=some (i,j) → PortClockShift.pair x=(i,j) →
    x.index 25=1 → Decision a x
| pp {i j : Nat} : a.meet=some (i,j) → PortClockShift.pair x=(i,j) →
    x.index 25=2 → Decision a x

def note (k : Nat) := block [.lit 25 k]
def paint := fork (.le 36 37) (note 2) (note 1)
def choose (t : Table) := screen t ;;ₚ fork (.le 92 1) (note 0) (color t ;;ₚ paint)

theorem tagged (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (k : Nat) :
    Runs sc u (note k) x (setI x 25 k) 1 := straight sc u x [.lit 25 k]

theorem Frame.tagged (k : Nat) (wide : 128≤header t) (lo : 128≤R) :
    Frame t u R x (setI x 25 k) := Frame.fixed wide lo
  (fun _ _=>set_ne _ _ (by omega)) rfl rfl rfl

theorem paintRun (sc : Scalars P) (u : Input F P) (h : Branch a i j (x.index 36))
    (l : x.index 37=1) (q : PortClockShift.pair x=(i,j))
    (wide : 128≤header t) (lo : 128≤R) :
    ∃y, Runs sc u paint x y 3 ∧ Frame t u R x y ∧ Decision a y := by
  rcases h with ⟨n,pp⟩|⟨n,no,pi⟩
  · have pass : test x (.le 36 37) := by change x.index 36≤x.index 37;omega
    exact ⟨_,(Runs.yes pass (tagged sc u x 2) (note 1)).mono (by decide),
      Frame.tagged 2 wide lo,Decision.pp pp q rfl⟩
  have pass : ¬test x (.le 36 37) := by change ¬x.index 36≤x.index 37;omega
  exact ⟨_,Runs.no pass (tagged sc u x 1) (note 2),
    Frame.tagged 1 wide lo,Decision.pi no pi q rfl⟩

theorem chooseRun (g: Awake t sc u V x) (wide:128≤header t) :
    ∃y,Runs sc u (choose t) x y (330*physical u.n*packet t u.n) ∧
      Frame t u g.R x y ∧ Decision g.X.line.desk y := by
  obtain ⟨z,run,h,p⟩:=screening g wide
  have pos:=g.strips.pos
  have low : 64≤physical u.n:=by unfold physical;omega
  have lo:=(p.panel.geo wide).2.2.2
  have credits:=Nat.mul_le_mul_left (physical u.n) (show 68≤packet t u.n by unfold packet;omega)
  cases c : post g.d with
  | none =>
    have q:post g.X.line.desk=none := (samePost g.view (logical g).1).symm.trans c
    have empty : g.X.line.desk.meet=none ∧ g.X.line.desk.discover=none:=by
      unfold post PortZero.links at q
      cases m:g.X.line.desk.meet with
      | some p => rw [m] at q; contradiction
      | none => rw [m] at q;exact ⟨rfl,q⟩
    exact ⟨_,(run.seq (Runs.yes (p.testMiss c) (tagged sc u z 0) (color t ;;ₚ paint))).mono
      (by rw [Nat.mul_assoc 320,Nat.mul_assoc 330];omega),h.join (Frame.tagged 0 wide lo),
      Decision.quiet empty.1 empty.2 rfl⟩
  | some ij =>
    obtain ⟨i,j⟩:=ij
    obtain ⟨k,l,f,b,e,r⟩:=colorChoice g p wide c
    obtain ⟨y,ticket,fr,d⟩:=paintRun sc u b e r wide lo
    exact ⟨y,(run.seq (Runs.no (p.testHit c).1 (l.seq ticket) (note 0))).mono
      (by rw [Nat.mul_assoc 320,Nat.mul_assoc 330];omega),h.join (f.join fr),d⟩

#print axioms chooseRun
end PortEpoch.Later.Selection
