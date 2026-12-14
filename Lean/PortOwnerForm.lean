import PortOwnerItinerary
import PortOwnerRoles
/-! A closed index-only branch language for the reconstruction microprogram. Every guard costs at most three comparison or jump instructions per atomic equality. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

inductive Form where
  | atom (i j : Nat)
  | both (p q : Form)
  | either (p q : Form)
  | neg (p : Form)

namespace Form
def ok (x : Ctrl F P) : Form → Bool
  | .atom i j=>decide (x.index i=x.index j)
  | .both p q=>ok x p && ok x q
  | .either p q=>ok x p || ok x q
  | .neg p=> !(ok x p)

def branch : Form→Cmd→Cmd→Cmd
  | .atom i j,l,r=>equal i j l r
  | .both p q,l,r=>p.branch (q.branch l r) r
  | .either p q,l,r=>p.branch l (q.branch l r)
  | .neg p,l,r=>p.branch r l

def cost : Form→Nat
  | .atom _ _=>3
  | .both p q=>p.cost+q.cost
  | .either p q=>p.cost+q.cost
  | .neg p=>p.cost

theorem use {l₀ r₀ : Cmd} {a : Nat} (p : Form)
    (body : Runs sc u (if ok x p then l₀ else r₀) x y a) :
    Runs sc u (p.branch l₀ r₀) x y (a+p.cost) := by
  induction p generalizing l₀ r₀ a with
  | atom i j =>
    simp only [ok,decide_eq_true_eq] at body
    by_cases h:x.index i=x.index j
    · rw [ite_eq_left h] at body
      exact (Runs.eq h body r₀).mono (by rw [cost];omega)
    rw [ite_eq_right h] at body
    exact Runs.ne h body l₀
  | both p q ih jh =>
    simp only [ok] at body
    rw [branch,cost]
    suffices Runs sc u (if ok x p then q.branch l₀ r₀ else r₀) x y (a+q.cost) from
      (ih this).mono (by omega)
    cases e:ok x p <;>simp only [e,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte] at body ⊢
    · exact body.mono (by omega)
    exact jh body
  | either p q ih jh =>
    simp only [ok] at body
    rw [branch,cost]
    suffices Runs sc u (if ok x p then l₀ else q.branch l₀ r₀) x y (a+q.cost) from
      (ih this).mono (by omega)
    cases e:ok x p <;>simp only [e,Bool.false_or,Bool.true_or,Bool.false_eq_true,↓reduceIte] at body ⊢
    · exact jh body
    exact body.mono (by omega)
  | neg p ih =>
    simp only [ok] at body
    rw [branch,cost]
    apply ih
    cases e:ok x p <;>simpa [e] using body

theorem take {l₀ : Cmd} {a : Nat} {p : Form} (proof : ok x p=true)
    (body : Runs sc u l₀ x y a) (other : Cmd) :
    Runs sc u (p.branch l₀ other) x y (a+p.cost) :=
  p.use (by rw [ite_eq_left proof];exact body)

theorem leave {r₀ : Cmd} {a : Nat} {p : Form} (proof : ¬ok x p=true)
    (body : Runs sc u r₀ x y a) (other : Cmd) :
    Runs sc u (p.branch other r₀) x y (a+p.cost) :=
  p.use (by rw [ite_eq_right proof];exact body)

#print axioms use
end Form

end Arm

end PortOwnerView

