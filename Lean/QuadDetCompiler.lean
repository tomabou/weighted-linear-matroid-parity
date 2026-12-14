import ParityRectRun

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Straight-line field expressions on four row registers and four column
registers. Each vertex compiles to one instruction. The binary case keeps
the left operand live while computing the right operand. Front and back
are arbitrary programs and do not need to be relocated.
-/
namespace QuadDetCompiler
open Lean.Grind ParityCode ParityMachine ParityRectRun

inductive Arith where
  | add
  | sub
  | mul

inductive Term where
  | read (row col : Fin 4)
  | bin (op : Arith) (left right : Term)

def instr (d : Nat) : Arith → Inst
  | .add => .plus (.reg d) (.reg d) (.reg (d+1))
  | .sub => .minus (.reg d) (.reg d) (.reg (d+1))
  | .mul => .prod (.reg d) (.reg d) (.reg (d+1))

def compile : Term → Nat → Program
  | .read a b, d => [.entry (.reg d) (.reg (a.val+2)) (.reg (b.val+6))]
  | .bin op l r, d => compile l d ++ compile r (d+1) ++ [instr d op]

variable {F P : Type}

def arith [Field F] (op : Arith) (a b : F) : F :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b

def denote [Field F] (u : Input F P) (ix : Nat → Nat) : Term → F
  | .read a b => u.a (ix (a.val+2)) (ix (b.val+6))
  | .bin op l r => arith op (denote u ix l) (denote u ix r)

structure Valid (u : Input F P) (ix : Nat → Nat) : Prop where
  row : ∀ i : Fin 4, ix (i.val+2) < u.m
  col : ∀ i : Fin 4, ix (i.val+6) < u.n

structure Wrote (x y : Ctrl F P) (d k : Nat) (v : F) : Prop where
  pc : y.pc = x.pc+k
  index : y.index = x.index
  value : y.value = x.value
  result : y.result = x.result
  out : y.field d = v
  keep : ∀ i, i < d → y.field i = x.field i

variable {x y z : Ctrl F P} {m n : Nat}
  {c : Ctrl F P → Op (Ctrl F P) F Answer}

theorem join (h : Segment c x y m) (a : Segment c y z n) : Segment c x z (m+n) := by
  induction h with
  | stay => rw [Nat.zero_add]; exact a
  | go e _ ih => rw [Nat.succ_add]; exact .go e (ih a)

theorem fetch {front back : Program} {op : Inst} (pc : x.pc = front.length) :
    (front ++ op::back).getD x.pc .abort = op := by
  rw [pc,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self,List.getElem?_cons_zero]
  rfl

theorem store (x : Ctrl F P) (d : Nat) (v : F) : Wrote x (fld x (x.pc+1) d v) d 1 v := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · simp [fld,put]
  intro i hi
  simp [fld,put,Nat.ne_of_lt hi]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} (sc : Scalars P)

theorem write_bin {front back : Program} {d : Nat} {op : Arith} {v w : F}
    (pc : x.pc = front.length) (l : x.field d = v) (r : x.field (d+1) = w) :
    code (front ++ instr d op :: back) sc u x =
      .step (fld x (x.pc+1) d (arith op v w)) := by
  rw [code,fetch pc]
  cases op <;> simp [instr,decode,Adr.atReg,fld,l,r,arith]

theorem write_read {front back : Program} {d : Nat} {a b : Fin 4}
    (pc : x.pc = front.length) (ok : Valid u x.index) :
    code (front ++ compile (.read a b) d ++ back) sc u x =
      .step (fld x (x.pc+1) d (denote u x.index (.read a b))) := by
  rw [code,compile,List.append_assoc,List.cons_append,List.nil_append,fetch pc]
  simp [decode,Adr.atReg,fld,ok.row a,ok.col b,denote]

theorem complete (e : Term) (d : Nat) {front back : Program}
    (pc : x.pc = front.length) (ok : Valid u x.index) :
    ∃ y, Segment (code (front ++ compile e d ++ back) sc u) x y (compile e d).length ∧
      Wrote x y d (compile e d).length (denote u x.index e) := by
  induction e generalizing d x front back with
  | read a b =>
    exact ⟨_,.go (write_read sc pc ok) (.stay _),store _ _ _⟩
  | bin op l r ihL ihR =>
    let L := compile l d
    let R := compile r (d+1)
    let z := instr d op
    obtain ⟨a,runL,hl⟩ := ihL d (back:=R ++ z::back) pc ok
    have startR : a.pc = (front ++ L).length := by rw [hl.pc,pc,List.length_append]
    obtain ⟨b,runR,hr⟩ := ihR (d+1) (front:=front++L) (back:=z::back)
      startR (by rw [hl.index];exact ok)
    have startZ : b.pc = (front ++ L ++ R).length := by simp only [hr.pc,startR,List.length_append,R]
    let v := denote u x.index (.bin op l r)
    let y := fld b (b.pc+1) d v
    have step : code ((front ++ L ++ R) ++ z::back) sc u b = .step y := by
      apply write_bin sc (op:=op) startZ
      · exact (hr.keep d (Nat.lt_succ_self _)).trans hl.out
      · exact hr.out.trans (by rw [hl.index])
    have last := store b d v
    refine ⟨y,?_,?_⟩
    · simp only [L,R,z,List.append_assoc] at runL runR step
      simp only [compile,List.length_append,List.length_cons,List.length_nil,
        List.append_assoc,List.cons_append,List.nil_append]
      exact join runL (join runR (.go step (.stay _)))
    refine ⟨?_,hr.index.trans hl.index,hr.value.trans hl.value,
      hr.result.trans hl.result,last.out,?_⟩
    · change b.pc+1 = _
      rw [hr.pc,hl.pc,compile,List.length_append,List.length_append]
      simp only [List.length_cons,List.length_nil,Nat.add_assoc]
    intro i hi
    exact (last.keep i hi).trans
      ((hr.keep i (Nat.lt_succ_of_lt hi)).trans (hl.keep i hi))

#print axioms join
#print axioms fetch
#print axioms store
#print axioms write_bin
#print axioms write_read
#print axioms complete
end QuadDetCompiler
