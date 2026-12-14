import PortDeepSwap
namespace PortDeep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)

def turn (c : Nat) := if c=1 then 0 else if c=0 then 1 else c
def choose (r i c d : Nat) := if r=0 ∨ r=i then c else turn d
def addressAt (x : Ctrl F P) (T i : Nat) := x.index (x.index (slot T i))
def word (x : Ctrl F P) (T N i : Nat) :=
  choose (addressAt x T i) (roles T N+i) (x.index (roles T N+i)) (x.index (addressAt x T i))
def SafeAt (x : Ctrl F P) (T i : Nat) :=
  49≤x.index (slot T i) ∧ (addressAt x T i=0 ∨ 49≤addressAt x T i)

theorem flipCode (r : Role) : turn (code r)=code (reverseRole r) := by cases r <;>rfl

def invert := equal 14 15 (block [.lit 14 0]) (equal 14 16 (block [.lit 14 1]) (block []))
def filter := equal 10 16 (block []) (equal 10 12 (block []) (block [.get 14 10] ;;ₚ invert))

theorem invertRun (sc : Scalars P) (u : Input F P) (one : x.index 15=1) (zero : x.index 16=0) :
    ∃y,Runs sc u invert x y 7 ∧ Untouched x y 14 14 ∧ y.index 14=turn (x.index 14) := by
  by_cases m : x.index 14=x.index 15
  · refine ⟨_,(Runs.eq m (straight sc u x [.lit 14 0]) _).mono (by decide),
      ⟨fun _ _=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,?_⟩
    rw [m,one];rfl
  by_cases n : x.index 14=x.index 16
  · refine ⟨_,(Runs.ne m (Runs.eq n (straight sc u x [.lit 14 1]) _) _).mono (by decide),
      ⟨fun _ _=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,?_⟩
    rw [n,zero];rfl
  refine ⟨x,(Runs.ne m (Runs.ne n (straight sc u x []) _) _).mono (by decide),
    ⟨fun _ _=>rfl,rfl,rfl,rfl⟩,?_⟩
  simp only [turn,ite_eq_right (show x.index 14 ≠ 1 by omega),ite_eq_right (show x.index 14 ≠ 0 by omega)]

theorem filterRun (sc : Scalars P) (u : Input F P) (one : x.index 15=1) (zero : x.index 16=0) :
    ∃y,Runs sc u filter x y 14 ∧ Untouched x y 14 14 ∧
      y.index 14=choose (x.index 10) (x.index 12) (x.index 14) (x.index (x.index 10)) := by
  have skip : Runs sc u (block []) x x 0 := straight sc u x []
  by_cases a : x.index 10=x.index 16
  · exact ⟨x,(Runs.eq a skip _).mono (by decide),⟨fun _ _=>rfl,rfl,rfl,rfl⟩,
      (ite_eq_left (Or.inl (a.trans zero))).symm⟩
  by_cases b : x.index 10=x.index 12
  · exact ⟨x,(Runs.ne a (Runs.eq b skip _) _).mono (by decide),⟨fun _ _=>rfl,rfl,rfl,rfl⟩,
      (ite_eq_left (Or.inr b)).symm⟩
  obtain ⟨y,k,f,e⟩ := invertRun (x:=after sc x [.get 14 10]) sc u one zero
  refine ⟨y,(Runs.ne a (Runs.ne b ((straight sc u x [.get 14 10]).seq k) _) _).mono (by decide),
    ⟨fun i g=>(f.same i g).trans (set_ne _ _ (by omega)),f.field,f.val,f.res⟩,?_⟩
  rw [choose,ite_eq_right (by omega)];exact e

#print axioms flipCode
#print axioms invertRun
#print axioms filterRun

end PortDeep
