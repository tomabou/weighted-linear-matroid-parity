import PortLaunchTally

/-! Verifiable register discipline for the linear decoder.  All unary
index registers changed here belong to 10:26; all price temporaries
are below the archive. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
open TensorBlocks (Table)

variable {F P : Type} {x y z : Ctrl F P}

structure Low (x y : Ctrl F P) : Prop where
  ix : ∀ k, k < 10 ∨ 27 ≤ k → y.index k = x.index k
  field : y.field = x.field
  value : ∀ k, 16 ≤ k → y.value k = x.value k
  result : y.result = x.result

theorem Low.trans (a : Low x y) (b : Low y z) : Low x z :=
  ⟨fun _ h => (b.ix _ h).trans (a.ix _ h),b.field.trans a.field,
    fun _ h => (b.value _ h).trans (a.value _ h),b.result.trans a.result⟩

theorem Low.refl (x : Ctrl F P) : Low x x := ⟨fun _ _ => rfl,rfl,fun _ _ => rfl,rfl⟩
theorem Still.low (a : Still x y) : Low x y :=
  ⟨a.ix,a.field,fun i _ => congrFun a.value i,a.result⟩

theorem Low.price (x : Ctrl F P) {k : Nat} (h : k < 16) (q : P) : Low x (setV x k q) :=
  ⟨fun _ _ => rfl,rfl,fun _ v => ite_eq_right (by omega),rfl⟩

def lowAtom : Atom → Bool
  | .lit d _ | .inc d | .dec d | .mov d _ => decide (10 ≤ d ∧ d < 27)
  | .addW (.reg d) _ _ | .subW (.reg d) _ _ | .half (.reg d) _ => decide (d < 16)
  | _ => false

variable [Field F] [IntModule P] [LE P]
theorem actLow (sc : Scalars P) (x : Ctrl F P) (a : Atom) (e : lowAtom a = true) :
    Low x (act sc x a) := by
  cases a <;> simp only [lowAtom,decide_eq_true_eq,Bool.false_eq_true] at e
  all_goals first
    | contradiction
    | exact ((Still.refl _).set e.1 e.2 _).low
    | skip
  case addW d _ _ | subW d _ _ | half d _ =>
    cases d <;> simp only [decide_eq_true_eq,Bool.false_eq_true] at e
    all_goals first | contradiction | exact Low.price _ e _

theorem afterLow (sc : Scalars P) (x : Ctrl F P) (as : List Atom)
    (e : as.all lowAtom = true) : Low x (after sc x as) := by
  induction as generalizing x with
  | nil => exact Low.refl _
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    exact (actLow _ _ _ e.1).trans (ih _ e.2)

variable [DecidableEq F] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {D : Job F P} {t : Table}

theorem Low.fresh (a : Low x y) (h : Fresh t D x) : Fresh t D y := by
  have hold : StencilQuiet.Hold (tape x) (tape y) :=
    ⟨fun i e => a.ix _ (by unfold StencilQuiet.Fixed at e;omega),
      fun i _ _ => congrFun a.field i⟩
  have := StencilQuiet.low t
  refine ⟨?_,a.result.trans h.result,hold.live h.live,hold.indexed h.live h.indexed,?_,?_,?_⟩
  · intro i b
    rw [a.value _ (by unfold Job.bank; omega),a.value _ (by unfold Job.bank;omega)]
    exact h.signed i b
  · rw [a.ix _ (by omega),h.ptr]
  · exact (a.ix _ (by omega)).trans h.base
  · intro i hi j hj
    rw [a.field]
    exact h.data i hi j hj

def sameW (i j : Nat) (yes no : Cmd) :=
  fork (.cost (.reg i) (.reg j)) (fork (.cost (.reg j) (.reg i)) yes no) no

variable {i j k : Nat} {a b : Cmd} [Std.IsLinearOrder P]

theorem eqW (h : x.value i = x.value j) (p : Runs sc u a x y k) (no : Cmd) :
    Runs sc u (sameW i j a no) x y (k+2) :=
  Runs.yes (d:=.cost (.reg i) (.reg j)) (by simp only [test,Adr.atReg,h];grind)
    (Runs.yes (d:=.cost (.reg j) (.reg i)) (by simp only [test,Adr.atReg,h];grind) p no) no

theorem neW (h : x.value i ≠ x.value j) (p : Runs sc u b x y k) (yes : Cmd) :
    Runs sc u (sameW i j yes b) x y (k+3) := by
  by_cases le : x.value i ≤ x.value j
  · exact Runs.yes (d:=.cost (.reg i) (.reg j)) le
      (Runs.no (d:=.cost (.reg j) (.reg i)) (by simp only [test,Adr.atReg];grind) p yes) b
  · exact (Runs.no (d:=.cost (.reg i) (.reg j)) le p
      (fork (.cost (.reg j) (.reg i)) yes b)).mono (by omega)

#print axioms Low.trans
#print axioms Low.refl
#print axioms Still.low
#print axioms Low.price
#print axioms actLow
#print axioms afterLow
#print axioms Low.fresh
#print axioms eqW
#print axioms neW

end PortLaunch
