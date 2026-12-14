import PortOwnerSeek
/-! Role kernel. A hidden child entrance never becomes eligible merely because the old dormant header contained a value. -/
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

open PortClockShift (code)
variable {found : Option (Nat×Nat)}

def fits (i m j h a b : Nat) : Prop :=
  a=1 ∧ j≠h ∧ b=m ∧ (m≠0 ∨ j=i ∨ j=i+1)

def pick : Form :=
  .both (.atom 42 17) (.both (.neg (.atom 36 34)) (.both (.atom 43 23)
    (.either (.neg (.atom 23 16)) (.either (.atom 36 18) (.atom 36 45)))))

def site : Form :=
  .both (.neg (.atom 36 24)) (.either (.atom 23 16) (.atom 44 17))

def plus : Form :=
  .both (.neg (.atom 28 16)) (.either (.both (.atom 26 24) site)
    (.both (.neg (.atom 26 24)) (.atom 36 24)))

def idle : Form := .both (.atom 28 16) (.either (.atom 36 24) site)

def tint := plus.branch (block [.lit 46 1])
  (idle.branch (block [.lit 46 2]) (block [.lit 46 0]))

def tone (x : Ctrl F P) (found : Option (Nat×Nat)) :=
  stance (x.index 36) (x.index 24) (x.index 23) (x.index 44) found

theorem pickCorrect (x : Ctrl F P) (zero : x.index 16=0)
    (one : x.index 17=1) (next : x.index 45=x.index 18+1) :
    Form.ok x pick=true ↔ fits (x.index 18) (x.index 23) (x.index 36) (x.index 34)
        (x.index 42) (x.index 43) := by
  simp [pick,Form.ok,zero,one,next,fits]

theorem tones (hit : outcome x found) (zero : x.index 16=0)
    (one : x.index 17=1) :
    (Form.ok x plus=true ↔ tone x found=.plus) ∧
    (Form.ok x idle=true ↔ tone x found=.idle) := by
  have good : Form.ok x site=true ↔
      eligible (x.index 36) (x.index 24) (x.index 23) (x.index 44):=by
    simp [Form.ok,site,eligible,zero,one]
  cases found with
  | none =>
    change x.index 28=0 at hit
    simp only [plus,idle,Form.ok,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not,zero,hit,tone,stance,good]
    split <;> grind only
  | some pair =>
    obtain ⟨a,b⟩:=pair
    obtain ⟨h,_,q⟩:=hit
    simp only [plus,idle,Form.ok,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not,zero,h,q,tone,stance,good]
    split <;> split <;> grind only

theorem tintRun (sc : Scalars P) (u : Input F P)
    (hit : outcome x found) (zero : x.index 16=0) (one : x.index 17=1) :
    Runs sc u tint x (setI x 46 (PortClockShift.code (tone x found))) 50 := by
  obtain ⟨p,q⟩:=tones hit zero one
  cases e:tone x found with
  | plus =>
    have h : Runs sc u (block [.lit 46 1]) x (setI x 46 1) 1:=straight sc u x _
    exact (Form.take (p.mpr e) h _).mono (by decide)
  | idle =>
    have h : Runs sc u (block [.lit 46 2]) x (setI x 46 2) 1:=straight sc u x _
    have no : ¬Form.ok x plus=true:=fun h=>by rw [p.mp h] at e;contradiction
    exact (Form.leave no (Form.take (q.mpr e) h _) _).mono (by decide)
  | minus =>
    have h : Runs sc u (block [.lit 46 0]) x (setI x 46 0) 1:=straight sc u x _
    have no : ¬Form.ok x plus=true:=fun h=>by rw [p.mp h] at e;contradiction
    have ne : ¬Form.ok x idle=true:=fun h=>by rw [q.mp h] at e;contradiction
    exact (Form.leave no (Form.leave ne h _) _).mono (by decide)

#print axioms tintRun

end Arm

end PortOwnerView

