import PortChartHop

/-!
Physical arena preallocation on the index tape: two counted N loops
around a counted width loop. Only literal increment, copy, comparison
and jump code is used. No unit-cost product of dynamic indices.
-/
namespace PortScanGrow
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortChart.Replay

variable {F P : Type} {x y z : Ctrl F P} {N w i n q k : Nat}

structure Gain (i n : Nat) (x y : Ctrl F P) : Prop where
  total : y.index 2=x.index 2+n
  fixed : ∀ j, j≠2 → (j<11 ∨ i≤j) → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {u : Input F P} {sc : Scalars P}

def Performs (sc : Scalars P) (u : Input F P) (N w i n q : Nat) (b : Cmd) :=
  ∀ x : Ctrl F P, x.index 1=N → x.index 5=w →
    ∃ y, Runs sc u b x y q ∧ Gain i n x y

def times (i : Nat) (b : Cmd) :=
  block [.lit i 0] ;;ₚ loop (.le 1 i) (b ;;ₚ block [.inc i])

theorem timesRun (h : 11≤i) {b : Cmd} (r : Performs sc u N w i n q b) :
    Performs sc u N w (i+1) (N*n) (N*(q+3)+2) (times i b) := by
  intro x dim _
  rename_i inner
  let I (k : Nat) (y : Ctrl F P) := Gain (i+1) (k*n) x y ∧ y.index i=k
  have boot : I 0 (setI x i 0) := by
    refine ⟨⟨?_,fun _ _ f=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,set_eq _ _ _⟩
    rw [set_ne _ _ (by omega),Nat.zero_mul,Nat.add_zero]
  have step (j : Nat) (small : j<N) (y : Ctrl F P) (p : I j y) :
      ¬test y (.le 1 i) ∧ ∃ z, Runs sc u (b ;;ₚ block [.inc i]) y z (q+1) ∧ I (j+1) z := by
    have a := (p.1.fixed 1 (by decide) (by omega)).trans dim
    have c := (p.1.fixed 5 (by decide) (by omega)).trans inner
    obtain ⟨z,e,g⟩ := r y a c
    have d := (g.fixed i (by omega) (by omega)).trans p.2
    refine ⟨by rw [test,a,p.2];omega,setI z i (z.index i+1),e.seq (straight sc u z [.inc i]),
      ⟨⟨?_,?_,g.field.trans p.1.field,g.val.trans p.1.val,g.res.trans p.1.res⟩,?_⟩⟩
    · rw [set_ne _ _ (by omega),g.total,p.1.total,Nat.succ_mul,Nat.add_assoc]
    · intro k kn f
      rw [set_ne _ _ (by omega),g.fixed k kn (by omega),p.1.fixed k kn f]
    · rw [set_eq,d]
  have stop (y : Ctrl F P) (g : I N y) : test y (.le 1 i) := by
    rw [test,g.1.fixed 1 (by decide) (by omega),dim,g.2];omega
  obtain ⟨y,j,a⟩ := iterate I boot step stop
  exact ⟨y,((straight sc u x [.lit i 0]).seq j).mono
    (by change 1+(N*(q+3)+1)≤_;omega),a.1⟩

def factor : Nat := 1024
def capacity (N w : Nat) := N*(N*(w*factor))
def fee (N w : Nat) := N*(N*((w*(factor+3)+2)+3)+2+3)+2
def grow := times 13 (times 12 (hop 2 5 factor))

theorem run (sc : Scalars P) (u : Input F P) (N w : Nat) :
    Performs sc u N w 14 (capacity N w) (fee N w) grow := by
  apply timesRun (by decide : 11≤13)
  apply timesRun (by decide : 11≤12)
  intro x _ inner
  have p := hopRun sc u x 2 5 factor (by decide) (by decide) (by decide)
  rw [inner] at p
  refine ⟨_,p,?_,?_,rfl,rfl,rfl⟩
  · rw [jumped,set_ne _ _ (by decide),set_eq]
  · intro i hi low
    rw [jumped,set_ne _ _ (by omega),set_ne _ _ hi]

theorem charged (hn : 0<N) (hw : 0<w) : fee N w≤1040*(N*N*w) := by
  have a : w*(factor+3)+2+3 ≤ 1032*w := by unfold factor;omega
  have b := Nat.mul_le_mul_left N a
  rw [Nat.mul_left_comm N 1032] at b
  have t := Nat.mul_pos hn hw
  have c := Nat.mul_le_mul_left N (show N*(w*(factor+3)+2+3)+2+3≤1037*(N*w) by omega)
  rw [Nat.mul_left_comm N 1037,←Nat.mul_assoc N N w] at c
  have v := Nat.mul_pos (Nat.mul_pos hn hn) hw
  unfold fee
  omega

#print axioms run
#print axioms charged
end PortScanGrow

