import TensorTape
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Structured fixed-size code for tensor-mode streaming. The body has no
input-dependent instruction address, no multiplication on indices, and
no primitive table operation. Every dynamic loop test and back edge is
counted. Scalar circuits, including their constants and inverses, run on
a fixed bank of actual field registers.
-/
namespace RollCode
open Lean.Grind ParityCode ParityMachine ParityRectRun

structure Tape (F : Type) where
  ix : Nat → Nat
  mem : Nat → F

variable {F P : Type}

def pack (x : Ctrl F P) (s : Tape F) (pc : Nat) : Ctrl F P :=
  {x with pc, index := s.ix, field := s.mem}

def setI (s : Tape F) (d v : Nat) : Tape F := {s with ix := put s.ix d v}
def setF (s : Tape F) (d : Nat) (v : F) : Tape F := {s with mem := put s.mem d v}

inductive Atom where
  | set (d v : Nat)
  | mov (d a : Nat)
  | inc (d : Nat)
  | dec (d : Nat)
  | zero
  | load (d p : Nat)
  | store (p d : Nat)
  | prod (p q r : Nat)

def instr : Atom → Inst
  | .set d v => .lit (.reg d) v
  | .mov d a => .mov (.reg d) (.reg a)
  | .inc d => .inc (.reg d) (.reg d)
  | .dec d => .dec (.reg d) (.reg d)
  | .zero => .minus (.reg 0) (.reg 0) (.reg 0)
  | .load d p => .plus (.reg d) (.ptr p) (.reg 0)
  | .store p d => .plus (.ptr p) (.reg d) (.reg 0)
  | .prod p q r => .prod (.ptr p) (.ptr q) (.ptr r)

def act [Field F] (s : Tape F) : Atom → Tape F
  | .set d v => setI s d v
  | .mov d a => setI s d (s.ix a)
  | .inc d => setI s d (s.ix d+1)
  | .dec d => setI s d (s.ix d-1)
  | .zero => setF s 0 (s.mem 0 - s.mem 0)
  | .load d p => setF s d (s.mem (s.ix p)+s.mem 0)
  | .store p d => setF s (s.ix p) (s.mem d+s.mem 0)
  | .prod p q r => setF s (s.ix p) (s.mem (s.ix q)*s.mem (s.ix r))

inductive Cmd where
  | skip
  | atom (a : Atom)
  | gates (k : Nat) (gs : List TensorTape.Gate)
  | seq (l r : Cmd)
  | loop (i j : Nat) (body : Cmd)

infixr:62 " ;;ₛ " => Cmd.seq

def size : Cmd → Nat
  | .skip => 0
  | .atom _ => 1
  | .gates _ gs => gs.length
  | .seq l r => size l + size r
  | .loop _ _ body => 1 + size body + 1

def branch (i j a : Nat) : Inst := .le (.reg j) (.reg i) a

def emit : Cmd → Nat → Program
  | .skip, _ => []
  | .atom a, _ => [instr a]
  | .gates k gs, _ => TensorTape.emit k gs
  | .seq l r, pc => emit l pc ++ emit r (pc + size l)
  | .loop i j c, pc =>
    branch i j (pc+(1+size c+1)) :: (emit c (pc+1) ++ [.jump pc])

theorem length (c : Cmd) (pc : Nat) : (emit c pc).length = size c := by
  induction c generalizing pc <;> simp_all [size,emit,TensorTape.emitted]
  omega

variable [Field F] [DecidableEq F]

inductive Eval : Cmd → Tape F → Tape F → Nat → Prop where
  | skip (x : Tape F) : Eval .skip x x 0
  | atom (x : Tape F) (a : Atom) : Eval (.atom a) x (act x a) 1
  | gates {x : Tape F} {k : Nat} {gs : List TensorTape.Gate} {f : Nat → F}
      (h : TensorTape.run gs k x.mem = some f) :
      Eval (.gates k gs) x {x with mem := f} gs.length
  | seq {l r : Cmd} {x y z : Tape F} {m n : Nat} :
      Eval l x y m → Eval r y z n → Eval (l ;;ₛ r) x z (m+n)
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

theorem halt (front back : Program) (x : Ctrl F P) (s : Tape F) (i j k : Nat)
    (h : s.ix j ≤ s.ix i) :
    code (front ++ branch i j k :: back) sc u (pack x s front.length) =
      .step (pack x s k) := by
  rw [code,QuadDetCompiler.fetch (by rfl)]
  simp only [branch,decode,Adr.atReg,pack,h,if_true]

theorem enter (front back : Program) (x : Ctrl F P) (s : Tape F) (i j k : Nat)
    (h : s.ix i < s.ix j) :
    code (front ++ branch i j k :: back) sc u (pack x s front.length) =
      .step (pack x s (front.length+1)) := by
  rw [code,QuadDetCompiler.fetch (by rfl)]
  simp only [branch,decode,Adr.atReg,pack,Nat.not_le.mpr h,if_false]

theorem jumpTo (front back : Program) (x : Ctrl F P) (s : Tape F) (k : Nat) :
    code (front ++ Inst.jump k :: back) sc u (pack x s front.length) =
      .step (pack x s k) := by
  rw [code,QuadDetCompiler.fetch (by rfl)]
  rfl

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem ctrlEq {x y : Ctrl F P} (pc : x.pc = y.pc) (ix : x.index = y.index)
    (mem : x.field = y.field) (v : x.value = y.value) (r : x.result = y.result) :
    x = y := by cases x; cases y; simp_all

theorem machine {c : Cmd} {s t : Tape F} {k : Nat} (e : Eval c s t k)
    (x : Ctrl F P) (front back : Program) :
    Segment (code (front ++ emit c front.length ++ back) sc u)
      (pack x s front.length) (pack x t (front.length + size c)) k := by
  induction e generalizing front back with
  | skip s => simp only [emit,size,List.append_nil,Nat.add_zero]; exact .stay _
  | atom s a =>
    simp only [emit,size,List.append_assoc,List.cons_append,List.nil_append]
    exact .go (atomic sc u _ _ _ _ _) (.stay _)
  | @gates s k gs f h =>
    obtain ⟨y,seg,ep,em,ei,er,ev⟩ := TensorTape.execute sc u
      (front:=front) (back:=back) (x:=pack x s front.length) rfl h
    have same : y = pack x {s with mem := f} (front.length+gs.length) :=
      ctrlEq ep ei em ev er
    rw [same] at seg
    exact seg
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
    Runs (l ;;ₛ r) x z (m+n) := by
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

#print axioms machine
#print axioms bounded
end RollCode
