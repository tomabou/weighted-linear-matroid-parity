import RollLoops

/-! Relocatable instruction blocks for sparse row-cache rebuilding.
The only extension relative to RollCode is a handful of actual scalar
and indirect pointer instructions. The interpreter in a proof is
discharged by a theorem about an embedded ParityCode.Segment. -/
namespace StencilCode
open Lean.Grind ParityCode ParityMachine ParityRectRun
open RollCode (Tape pack setI setF branch halt enter jumpTo)

variable {F P : Type} [Field F] [DecidableEq F]

inductive Atom where
  | set (d v : Nat)
  | mov (d a : Nat)
  | inc (d : Nat)
  | get (d a : Nat)
  | save (d a : Nat)
  | mul (a b : Nat)
  | add (a : Nat)
  | store (d a : Nat)

def instr : Atom → Inst
  | .set d v => .lit (.reg d) v
  | .mov d a => .mov (.reg d) (.reg a)
  | .inc d => .inc (.reg d) (.reg d)
  | .get d a => .mov (.reg d) (.ptr a)
  | .save d a => .mov (.ptr d) (.reg a)
  | .mul a b => .prod (.reg 0) (.ptr a) (.ptr b)
  | .add a => .plus (.reg 0) (.ptr a) (.reg 0)
  | .store d a => .plus (.ptr d) (.reg 0) (.ptr a)

def act (x : Tape F) : Atom → Tape F
  | .set d v => setI x d v
  | .mov d a => setI x d (x.ix a)
  | .inc d => setI x d (x.ix d+1)
  | .get d a => setI x d (x.ix (x.ix a))
  | .save d a => setI x (x.ix d) (x.ix a)
  | .mul a b => setF x 0 (x.mem (x.ix a)*x.mem (x.ix b))
  | .add a => setF x 0 (x.mem (x.ix a)+x.mem 0)
  | .store d a => setF x (x.ix d) (x.mem 0+x.mem (x.ix a))

inductive Cmd where
  | skip
  | atom (a : Atom)
  | part (c : RollCode.Cmd)
  | seq (l r : Cmd)
  | loop (i j : Nat) (body : Cmd)

infixr:62 " ;;ₜ " => Cmd.seq

def size : Cmd → Nat
  | .skip => 0
  | .atom _ => 1
  | .part c => RollCode.size c
  | .seq l r => size l + size r
  | .loop _ _ c => 1 + size c + 1

def emit : Cmd → Nat → Program
  | .skip, _ => []
  | .atom a, _ => [instr a]
  | .part c, pc => RollCode.emit c pc
  | .seq l r, pc => emit l pc ++ emit r (pc + size l)
  | .loop i j c, pc =>
    branch i j (pc+(1+size c+1)) :: (emit c (pc+1) ++ [.jump pc])

theorem length (c : Cmd) (pc : Nat) : (emit c pc).length=size c := by
  induction c generalizing pc <;> simp_all [size,emit,RollCode.length]
  omega

inductive Eval : Cmd → Tape F → Tape F → Nat → Prop where
  | skip (x : Tape F) : Eval .skip x x 0
  | atom (x : Tape F) (a : Atom) : Eval (.atom a) x (act x a) 1
  | part {x y : Tape F} {c : RollCode.Cmd} {j : Nat} (run : RollCode.Eval c x y j) :
    Eval (.part c) x y j
  | seq {l r : Cmd} {x y z : Tape F} {m n : Nat} :
      Eval l x y m → Eval r y z n → Eval (l ;;ₜ r) x z (m+n)
  | stop {x : Tape F} {i j : Nat} {c : Cmd}
      (done : x.ix j ≤ x.ix i) : Eval (.loop i j c) x x 1
  | again {x y z : Tape F} {i j : Nat} {c : Cmd} {m n : Nat}
      (go : x.ix i < x.ix j) (body : Eval c x y m)
      (tail : Eval (.loop i j c) y z n) : Eval (.loop i j c) x z (m+2+n)

variable [IntModule P] [LE P] [DecidableLE P] (sc : Scalars P) (u : Input F P)

theorem atomic (front back : Program) (x : Ctrl F P) (s : Tape F) (a : Atom) :
    code (front ++ instr a :: back) sc u (pack x s front.length) =
      .step (pack x (act s a) (front.length+1)) := by
  rw [code,QuadDetCompiler.fetch (by rfl)]
  cases a <;> rfl

theorem machine {c : Cmd} {s t : Tape F} {k : Nat} (e : Eval c s t k)
    (x : Ctrl F P) (front back : Program) :
    Segment (code (front ++ emit c front.length ++ back) sc u)
      (pack x s front.length) (pack x t (front.length + size c)) k := by
  induction e generalizing front back with
  | skip s => simp only [emit,size,List.append_nil,Nat.add_zero]; exact .stay _
  | atom s a =>
    simp only [emit,size,List.append_assoc,List.cons_append,List.nil_append]
    exact .go (atomic sc u _ _ _ _ _) (.stay _)
  | part h => exact RollCode.machine sc u h x front back
  | @seq l r s t z m n _ _ ih jh =>
    have left := ih front (emit r (front.length+size l) ++ back)
    have right := jh (front ++ emit l front.length) back
    simp only [List.length_append,length,List.append_assoc,Nat.add_assoc] at left right
    simp only [emit,size,List.append_assoc]
    exact QuadDetCompiler.join left right
  | @stop s i j c done =>
    simp only [emit,size,List.append_assoc,List.cons_append]
    exact .go (halt sc u _ _ _ _ _ _ _ done) (.stay _)
  | @again s t z i j c m n go _ _ ih jh =>
    let test := branch i j (front.length+(1+size c+1))
    let start := front ++ [test]
    let middle := start ++ emit c (front.length+1)
    have branchStep := enter sc u front (emit c (front.length+1) ++ Inst.jump front.length::back)
      x s i j (front.length+(1+size c+1)) go
    have inside := ih start (Inst.jump front.length :: back)
    have loopBack := jumpTo sc u middle back x t front.length
    have more := jh front back
    simp only [middle,start,test,List.length_append,length,List.length_cons,List.length_nil,
      List.append_assoc,List.cons_append,List.nil_append,emit,size] at inside loopBack more ⊢
    rw [show front.length + (0+1) + size c = front.length+(size c+1) by omega] at inside
    have tail := Segment.go loopBack more
    have body := QuadDetCompiler.join inside tail
    rw [show m+2+n=m+(n+1)+1 by omega]
    exact .go branchStep body

def Runs (c : Cmd) (s t : Tape F) (k : Nat) := ∃ j, Eval c s t j ∧ j ≤ k

theorem Runs.atom (s : Tape F) (a : Atom) : Runs (.atom a) s (act s a) 1 :=
  ⟨_,.atom _ _,Nat.le_refl _⟩

theorem Runs.seq {l r : Cmd} {x y z : Tape F} {m n : Nat}
    (left : Runs l x y m) (right : Runs r y z n) :
    Runs (l ;;ₜ r) x z (m+n) := by
  obtain ⟨i,li,a⟩ := left
  obtain ⟨j,rj,b⟩ := right
  exact ⟨_,.seq li rj,Nat.add_le_add a b⟩

theorem Runs.mono {l : Cmd} {x y : Tape F} {m n : Nat}
    (h : Runs l x y m) (le : m ≤ n) : Runs l x y n := by
  obtain ⟨i,e,hi⟩ := h
  exact ⟨i,e,Nat.le_trans hi le⟩

theorem bounded {c : Cmd} {s t : Tape F} {k : Nat} (e : Runs c s t k)
    (x : Ctrl F P) (front back : Program) :
    ∃ j, Segment (code (front ++ emit c front.length ++ back) sc u)
      (pack x s front.length) (pack x t (front.length + size c)) j ∧ j ≤ k := by
  obtain ⟨j,h,le⟩ := e
  exact ⟨j,machine sc u h x front back,le⟩

theorem iterate {s : Tape F} {n k i j : Nat} {body : Cmd}
    (I : Nat → Tape F → Prop) (start : I 0 s)
    (step : ∀ a, a < n → ∀ x, I a x →
      x.ix i < x.ix j ∧ ∃ y, Runs body x y k ∧ I (a+1) y)
    (stop : ∀ x, I n x → x.ix j ≤ x.ix i) :
    ∃ t, Runs (.loop i j body) s t (n*(k+2)+1) ∧ I n t := by
  suffices aux : ∀ r a, a+r=n → ∀ x, I a x →
      ∃ t, Runs (.loop i j body) x t (r*(k+2)+1) ∧ I n t from
    aux n 0 (by omega) s start
  intro r
  induction r with
  | zero =>
    intro a eq x h
    rw [Nat.add_zero] at eq
    subst a
    exact ⟨x,⟨_,.stop (stop x h),by simp⟩,h⟩
  | succ r ih =>
    intro a eq x h
    obtain ⟨go,y,⟨m,e,em⟩,hy⟩ := step a (by omega) x h
    obtain ⟨z,⟨l,p,pl⟩,hz⟩ := ih (a+1) (by omega) y hy
    exact ⟨z,⟨_,.again go e p,by rw [Nat.succ_mul];omega⟩,hz⟩

def block : List Atom → Cmd
  | [] => .skip
  | a::as => .atom a ;;ₜ block as

def after (x : Tape F) : List Atom → Tape F
  | [] => x
  | a::as => after (act x a) as

theorem straight (x : Tape F) (as : List Atom) :
    Runs (block as) x (after x as) as.length := by
  induction as generalizing x with
  | nil => exact ⟨_,.skip _,Nat.le_refl _⟩
  | cons a as ih =>
    rw [List.length_cons,Nat.add_comm]
    exact (Runs.atom _ _).seq (ih _)

theorem part {x y : Tape F} {c : RollCode.Cmd} {j : Nat}
    (h : RollCode.Runs c x y j) : Runs (.part c) x y j := by
  obtain ⟨k,r,l⟩ := h
  exact ⟨k,.part r,l⟩

#print axioms machine
#print axioms iterate
#print axioms straight
#print axioms part
end StencilCode
