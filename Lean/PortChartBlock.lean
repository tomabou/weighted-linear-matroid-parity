import PortChartCode

/-! Straight-line code, guarded input and inverse, equality branching, and exact loop overhead. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


def setI (x : Ctrl F P) (a i : Nat) := {x with index := put x.index a i}
def setF (x : Ctrl F P) (a : Nat) (f : F) := {x with field := put x.field a f}
def setV (x : Ctrl F P) (a : Nat) (v : P) := {x with value := put x.value a v}

inductive Atom where
  | lit (d n : Nat)
  | mov (d i : Nat)
  | inc (d : Nat)
  | dec (d : Nat)
  | get (d i : Nat)
  | save (d i : Nat)
  | one (d : Nat)
  | add (d i j : Nat)
  | sub (d i j : Nat)
  | prod (d i j : Nat)
  | addW (d i j : Adr)
  | subW (d i j : Adr)
  | half (d i : Adr)

def instr : Atom → Inst
  | .lit d n => .lit (.reg d) n
  | .mov d i => .mov (.reg d) (.reg i)
  | .inc d => .inc (.reg d) (.reg d)
  | .dec d => .dec (.reg d) (.reg d)
  | .get d i => .mov (.reg d) (.ptr i)
  | .save d i => .mov (.ptr d) (.reg i)
  | .one d => .one (.ptr d)
  | .add d i j => .plus (.ptr d) (.ptr i) (.ptr j)
  | .sub d i j => .minus (.ptr d) (.ptr i) (.ptr j)
  | .prod d i j => .prod (.ptr d) (.ptr i) (.ptr j)
  | .addW d i j => .addW d i j
  | .subW d i j => .subW d i j
  | .half d i => .half d i

def act (sc : Scalars P) (x : Ctrl F P) : Atom → Ctrl F P
  | .lit d n => setI x d n
  | .mov d i => setI x d (x.index i)
  | .inc d => setI x d (x.index d+1)
  | .dec d => setI x d (x.index d-1)
  | .get d i => setI x d (x.index (x.index i))
  | .save d i => setI x (x.index d) (x.index i)
  | .one d => setF x (x.index d) 1
  | .add d i j => setF x (x.index d) (x.field (x.index i) + x.field (x.index j))
  | .sub d i j => setF x (x.index d) (x.field (x.index i) - x.field (x.index j))
  | .prod d i j => setF x (x.index d) (x.field (x.index i) * x.field (x.index j))
  | .addW d i j => setV x (d.atReg x.index) (x.value (i.atReg x.index)+x.value (j.atReg x.index))
  | .subW d i j => setV x (d.atReg x.index) (x.value (i.atReg x.index)-x.value (j.atReg x.index))
  | .half d i => setV x (d.atReg x.index) (sc.half (x.value (i.atReg x.index)))

def block : List Atom → Cmd
  | [] => skip
  | a::as => one (instr a) ;;ₚ block as

def after (sc : Scalars P) (x : Ctrl F P) : List Atom → Ctrl F P
  | [] => x
  | a::as => after sc (act sc x a) as

theorem straight (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (as : List Atom) :
    Runs sc u (block as) x (after sc x as) as.length := by
  induction as generalizing x with
  | nil => exact Runs.skip _ _ _
  | cons a as ih =>
    have run : Runs sc u (one (instr a)) x (act sc x a) 1 := by
      apply Runs.op
      intro p
      cases a <;> rfl
    exact (run.seq (ih _)).mono (by simp [Nat.add_comm])

def read (d i j : Nat) := one (.entry (.ptr d) (.reg i) (.reg j))
def inverse (d i : Nat) := one (.inv (.ptr d) (.ptr i))

theorem readRun (sc : Scalars P) (d : Nat) (hi : x.index i < u.m) (hj : x.index j < u.n) :
    Runs sc u (read d i j) x (setF x (x.index d) (u.a (x.index i) (x.index j))) 1 := by
  apply Runs.op
  intro p
  change (if x.index i < u.m ∧ x.index j < u.n then Op.step
    (jump (setF x (x.index d) (u.a (x.index i) (x.index j))) (p+1)) else .abort) = _
  rw [ite_eq_left ⟨hi,hj⟩]

theorem invRun (sc : Scalars P) (u : Input F P) (d : Nat) (h : x.field (x.index i) ≠ 0) :
    Runs sc u (inverse d i) x (setF x (x.index d) (x.field (x.index i))⁻¹) 1 := by
  apply Runs.op
  intro p
  change (if x.field (x.index i)=0 then Op.abort else
    Op.step (jump (setF x (x.index d) (x.field (x.index i))⁻¹) (p+1))) = _
  rw [ite_eq_right h]

def equal (i j : Nat) (yes no : Cmd) := fork (.le i j) (fork (.le j i) yes no) no

variable {t : Nat} {a₁ a₂ : Cmd}

theorem Runs.eq (h : x.index i = x.index j) (g : Runs sc u a₁ x y t) (no : Cmd) :
    Runs sc u (equal i j a₁ no) x y (t+2) :=
  Runs.yes (d:=.le i j) (by rw [test,h];omega)
    (Runs.yes (d:=.le j i) (by rw [test,h];omega) g no) no

theorem Runs.ne (h : x.index i ≠ x.index j) (g : Runs sc u a₂ x y t) (yes : Cmd) :
    Runs sc u (equal i j yes a₂) x y (t+3) := by
  by_cases le : x.index i ≤ x.index j
  · exact Runs.yes (d:=.le i j) le (Runs.no (d:=.le j i) (by rw [test];omega) g yes) a₂
  · exact (Runs.no (d:=.le i j) le g (fork (.le j i) yes a₂)).mono (by omega)

theorem iterate {n k : Nat} {d : Check} {body : Cmd}
    (I : Nat → Ctrl F P → Prop) (start : I 0 x)
    (step : ∀ a, a < n → ∀ y, I a y →
      ¬test y d ∧ ∃ z, Runs sc u body y z k ∧ I (a+1) z)
    (stop : ∀ y, I n y → test y d) :
    ∃ y, Runs sc u (loop d body) x y (n*(k+2)+1) ∧ I n y := by
  suffices aux : ∀ r a, a+r=n → ∀ y, I a y →
      ∃ z, Runs sc u (loop d body) y z (r*(k+2)+1) ∧ I n z from
    aux n 0 (by omega) x start
  intro r
  induction r with
  | zero =>
    intro a e y h
    rw [Nat.add_zero] at e
    subst a
    exact ⟨_,(Runs.stop sc u (stop y h) _).mono (by simp),h⟩
  | succ r ih =>
    intro a e y h
    obtain ⟨go,z,p,hz⟩ := step a (by omega) y h
    obtain ⟨w,q,hw⟩ := ih (a+1) (by omega) z hz
    exact ⟨_,(Runs.again go p q).mono (by rw [Nat.succ_mul];omega),hw⟩

end PortChart

