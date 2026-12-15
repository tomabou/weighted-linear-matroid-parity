import PortPriceBankCursor

/-! Source of the sign flag is the actual winner/row identity. The
controller never tests membership in a ghost basis list. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine

def signBoth (q : Nat) : List Atom := [.lit 72 q,.lit 73 q]
def signLeft (q : Nat) : List Atom := [.lit 72 q,.lit 73 0]
def normalSign := equal 51 30 (block (signBoth 1)) (block (signBoth 0))
def launchSign := equal 51 31 (block (signLeft 0))
  (equal 51 32 (block (signLeft 0)) (block (signLeft 1)))
def launchSetup : List Atom := [.lit 62 1]
def setLaunch := block launchSetup ;;ₚ launchSign

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Ctrl F P} {sc : Scalars P} {u : Input F P}

structure Flags (x y : Ctrl F P) (l r : Nat) : Prop where
  f : Fixed x y
  left : y.index 72=l
  right : y.index 73=r
  index : ∀ i, i≠72 → i≠73 → y.index i=x.index i

omit [DecidableEq F] [DecidableLE P] in
theorem setBoth (l r : Nat) :
    Flags x (after sc x [.lit 72 l,.lit 73 r]) l r := by
  exact ⟨⟨fun i h => by simp [after,act,setI,put,show i≠72 by omega,show i≠73 by omega],
    rfl,rfl,rfl⟩,rfl,rfl,fun i a b => by simp [after,act,setI,put,a,b]⟩

theorem normalFlags :
    ∃ y, Runs sc u normalSign x y 5 ∧
      Flags x y (if x.index 51=x.index 30 then 1 else 0) (if x.index 51=x.index 30 then 1 else 0) := by
  by_cases e : x.index 51=x.index 30
  · exact ⟨_,(Runs.eq (i:=51) (j:=30) e (straight sc u x (signBoth 1)) _).mono
      (by decide),by rw [ite_eq_left e]; exact setBoth 1 1⟩
  · exact ⟨_,Runs.ne (i:=51) (j:=30) e (straight sc u x (signBoth 0)) _,
      by rw [ite_eq_right e]; exact setBoth 0 0⟩

theorem launchFlags :
    ∃ y, Runs sc u launchSign x y 8 ∧
      Flags x y (if x.index 51≠x.index 31 ∧ x.index 51≠x.index 32 then 1 else 0) 0 := by
  by_cases a : x.index 51=x.index 31
  · exact ⟨_,(Runs.eq (i:=51) (j:=31) a (straight sc u x (signLeft 0)) _).mono
      (by decide),by rw [ite_eq_right (fun h => h.1 a)]; exact setBoth (sc:=sc) (x:=x) 0 0⟩
  · by_cases b : x.index 51=x.index 32
    · exact ⟨_,(Runs.ne (i:=51) (j:=31) a ((Runs.eq (i:=51) (j:=32) b
          (straight sc u x (signLeft 0)) _)) _).mono
        (by decide),by rw [ite_eq_right (fun h => h.2 b)]; exact setBoth (sc:=sc) (x:=x) 0 0⟩
    · exact ⟨_,Runs.ne (i:=51) (j:=31) a (Runs.ne (i:=51) (j:=32) b
        (straight sc u x (signLeft 1)) _) _,by rw [ite_eq_left ⟨a,b⟩];exact setBoth 1 0⟩

#print axioms normalFlags
#print axioms launchFlags
end PortChart.PriceBank
