import TensorCertificate

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A total instruction expansion. If a branch is inapplicable in the
current field its inverse-of-zero requests return zero, never abort.
Such a branch's answers will be discarded. The mux opcode below is a
macro for actual parity-machine instructions, not a primitive.
-/
namespace TensorTotal
open Lean.Grind TensorTape TensorForms ParityCode ParityRectRun ParityMachine

inductive Action where
  | raw (g : Gate)
  | mux (flag z yesOp noOp : Nat)

variable {F P I J : Type} [Field F] [DecidableEq F]

def total (m : Nat → F) : Action → F
  | .raw g => (eval m g).getD 0
  | .mux i z a b => if m i = 0 then m a + m z else m b + m z

def applyAll : List Action → Nat → (Nat → F) → (Nat → F)
  | [], _, m => m
  | a::as, k, m => applyAll as (k+1) (put m k (total m a))

theorem append (a b : List Action) (k : Nat) (m : Nat → F) :
    applyAll (a++b) k m = applyAll b (k+a.length) (applyAll a k m) := by
  induction a generalizing k m with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append,applyAll,ih,List.length_cons,applyAll]
    rw [Nat.add_comm as.length,←Nat.add_assoc]

theorem keep (p : List Action) {k i : Nat} (m : Nat → F) (hi : i < k) :
    applyAll p k m i = m i := by
  induction p generalizing k m with
  | nil => rfl
  | cons a as ih =>
    rw [applyAll,ih _ (by omega)]
    simp [put,Nat.ne_of_lt hi]

theorem faithful {p : List Gate} {k : Nat} {m y : Nat → F} (ok : run p k m = some y) :
    applyAll (p.map Action.raw) k m = y := by
  induction p generalizing k m with
  | nil => cases ok; rfl
  | cons g gs ih =>
    rw [run] at ok
    cases e : eval m g with
    | none => simp [e] at ok
    | some v =>
      rw [e,Option.bind_some] at ok
      simp only [List.map_cons,applyAll,total,e,Option.getD_some]
      exact ih ok

def guarded (pc i : Nat) (yesOp noOp : Inst) : Program :=
  [.iszero (.reg i) (pc+3),noOp,.jump (pc+5),yesOp,.jump (pc+5)]

def micro (pc d : Nat) : Action → Program
  | .raw (.inv i) => guarded pc i (.minus (.reg d) (.reg i) (.reg i)) (.inv (.reg d) (.reg i))
  | .raw g => [instr d g]
  | .mux i z a b => guarded pc i
    (.plus (.reg d) (.reg a) (.reg z)) (.plus (.reg d) (.reg b) (.reg z))

def compile : Nat → Nat → List Action → Program
  | _, _, [] => []
  | pc, d, a::as =>
    let u := micro pc d a
    u ++ compile (pc+u.length) (d+1) as

def tick : Action → Nat
  | .raw (.inv _) | .mux .. => 3
  | .raw _ => 1

def ticks (p : List Action) := (p.map tick).sum

theorem ticks_le (p : List Action) : ticks p ≤ 3*p.length := by
  induction p with
  | nil => simp [ticks]
  | cons a as ih =>
    have h : tick a ≤ 3 := by
      cases a with
      | raw g => cases g <;> simp [tick]
      | mux => exact Nat.le_refl _
    change tick a + ticks as ≤ 3*(as.length+1)
    omega

theorem length_le (pc k : Nat) (p : List Action) :
    (compile pc k p).length ≤ 5*p.length := by
  induction p generalizing pc k with
  | nil => simp [compile]
  | cons a as ih =>
    have h : (micro pc k a).length ≤ 5 := by
      cases a with
      | raw g => cases g <;> simp [micro,guarded]
      | mux => exact Nat.le_refl _
    have less := ih (pc+(micro pc k a).length) (k+1)
    rw [compile,List.length_append,List.length_cons]
    omega

variable [IntModule P] [LE P] [DecidableLE P] (sc : Scalars P) (u : Input F P)
  {front back : Program} {x : Ctrl F P}

theorem fetch {body : Program} {i : Nat} {op : Inst}
    (pc : x.pc = front.length+i) (located : body[i]? = some op) :
    code (front ++ body ++ back) sc u x = decode sc u x op := by
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp located
  rw [code,List.getD_eq_getElem?_getD,pc,List.getElem?_append_left
    (by rw [List.length_append]; omega),List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,located,Option.getD_some]

theorem guard_run {i d : Nat} {yesOp noOp : Inst} {a b : F}
    (pc : x.pc = front.length)
    (hit : x.field i = 0 → ∀ t, decode sc u (jump x t) yesOp =
      .step (fld x (t+1) d a))
    (miss : x.field i ≠ 0 → ∀ t, decode sc u (jump x t) noOp =
      .step (fld x (t+1) d b)) :
    Segment (code (front ++ guarded front.length i yesOp noOp ++ back) sc u) x
      (fld x (front.length+5) d (if x.field i = 0 then a else b)) 3 := by
  let C := code (front ++ guarded front.length i yesOp noOp ++ back) sc u
  have e : C x = .step (if x.field i = 0 then jump x (front.length+3)
      else jump x (front.length+1)) := by
    unfold C
    rw [fetch sc u (i:=0) (op:=.iszero (.reg i) (front.length+3)) pc rfl]
    simp [decode,Adr.atReg,jump,pc]
  split
  next z =>
    rw [if_pos z] at e
    have w : C (jump x (front.length+3)) = .step (fld x (front.length+4) d a) := by
      unfold C
      rw [fetch sc u (i:=3) (op:=yesOp) rfl rfl,hit z]
    have j : C (fld x (front.length+4) d a) = .step (fld x (front.length+5) d a) := by
      unfold C
      rw [fetch sc u (i:=4) (op:=.jump (front.length+5)) rfl rfl]
      rfl
    exact .go e (.go w (.go j (.stay _)))
  next nz =>
    rw [if_neg nz] at e
    have w : C (jump x (front.length+1)) = .step (fld x (front.length+2) d b) := by
      unfold C
      rw [fetch sc u (i:=1) (op:=noOp) rfl rfl,miss nz]
    have j : C (fld x (front.length+2) d b) = .step (fld x (front.length+5) d b) := by
      unfold C
      rw [fetch sc u (i:=2) (op:=.jump (front.length+5)) rfl rfl]
      rfl
    exact .go e (.go w (.go j (.stay _)))

theorem raw_run {g : Gate} {d : Nat} {v : F}
    (pc : x.pc = front.length) (ok : eval x.field g = some v) :
    Segment (code (front ++ [instr d g] ++ back) sc u) x (fld x (front.length+1) d v) 1 := by
  have e := TensorTape.single sc u (back:=back) (k:=d) pc ok
  rw [pc] at e
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  exact .go e (.stay _)

theorem micro_run (a : Action) (d : Nat) (pc : x.pc = front.length) :
    Segment (code (front ++ micro front.length d a ++ back) sc u) x
      (fld x (front.length+(micro front.length d a).length) d (total x.field a)) (tick a) := by
  cases a with
  | raw g =>
    cases g with
    | inv i =>
      have eq : total x.field (.raw (.inv i)) = if x.field i = 0 then 0 else (x.field i)⁻¹ := by
        simp [total,eval]
        split <;> rfl
      rw [eq]
      apply guard_run sc u pc
      · intro _ t
        simp [decode,Adr.atReg,jump,fld]
        grind
      · intro nz t
        simp [decode,Adr.atReg,jump,fld,nz]
    | _ => exact raw_run sc u pc rfl
  | mux i z a b => exact guard_run sc u pc (by intros; rfl) (by intros; rfl)

theorem segment (p : List Action) (d : Nat) (pc : x.pc = front.length) :
    ∃ y, Segment (code (front ++ compile front.length d p ++ back) sc u) x y (ticks p) ∧
      y.pc = front.length+(compile front.length d p).length ∧
      y.field = applyAll p d x.field ∧ y.index = x.index ∧
      y.result = x.result ∧ y.value = x.value := by
  induction p generalizing d x front with
  | nil => exact ⟨x,.stay _,pc,rfl,rfl,rfl,rfl⟩
  | cons a as ih =>
    let b := micro front.length d a
    let z := fld x (front.length+b.length) d (total x.field a)
    have next : z.pc = (front++b).length := by simp [z,fld]
    have step := micro_run sc u (back:=compile (front.length+b.length) (d+1) as ++ back) a d pc
    obtain ⟨y,w,ep,ef,ei,er,ev⟩ := ih (d+1) next
    rw [List.length_append] at w ep
    refine ⟨y,?_,?_,ef,ei,er,ev⟩
    · simp only [List.append_assoc,b] at w step
      simp only [compile,List.append_assoc,ticks,List.map_cons,List.sum_cons]
      exact QuadDetCompiler.join step w
    · rw [compile,List.length_append,←Nat.add_assoc]
      exact ep

/-- Arithmetic circuit data, now allowing macros for field dispatch. -/
structure Plan (I J : Type) where
  gen : (I → Nat) → Nat → List Action
  ref : (I → Nat) → Nat → J → Nat
  fee : Nat
  count : ∀ s k, (gen s k).length = fee

def Works (c : Plan I J) (D : I → Prop) (E : J → Prop) (f : (I → F) → J → F) : Prop :=
  ∀ (s : I → Nat) (k : Nat) (m : Nat → F) (a : I → F), Live D s k m a →
    Live E (c.ref s k) (k+c.fee) (applyAll (c.gen s k) k m) (f a)

def lift (a : Circuit I J) : Plan I J :=
  ⟨fun s k => (a.gen s k).map Action.raw,a.ref,a.fee,fun s k => by simp [a.count]⟩

theorem lifted {a : Circuit I J} {D : I → Prop} {E : J → Prop} {f : (I → F) → J → F}
    (ok : Realizes a D E f) : Works (lift a) D E f := by
  intro s k m x live
  obtain ⟨y,w,p⟩ := ok s k m x live
  unfold lift
  simp only [faithful w]
  exact p

theorem Works.machine {a : Plan I J} {D : I → Prop} {E : J → Prop}
    {f : (I → F) → J → F} (ok : Works a D E f) {s : I → Nat} {k : Nat} {v : I → F}
    (pc : x.pc = front.length) (live : Live D s k x.field v) :
    ∃ y j, Segment (code (front ++ compile front.length k (a.gen s k) ++ back) sc u) x y j ∧
      j ≤ 3*a.fee ∧ y.pc = front.length + (compile front.length k (a.gen s k)).length ∧
      Live E (a.ref s k) (k+a.fee) y.field (f v) ∧
      (∀ i, i < k → y.field i = x.field i) ∧ y.index = x.index ∧
      y.result = x.result ∧ y.value = x.value := by
  obtain ⟨y,w,ep,ef,ei,er,ev⟩ := segment sc u (back:=back) (a.gen s k) k pc
  refine ⟨y,_,w,?_,ep,?_,?_,ei,er,ev⟩
  · have b := ticks_le (a.gen s k)
    rw [a.count] at b
    exact b
  · rw [ef]
    exact ok _ _ _ _ live
  · intro i hi
    rw [ef]
    exact keep _ _ hi

#print axioms append
#print axioms keep
#print axioms faithful
#print axioms ticks_le
#print axioms length_le
#print axioms fetch
#print axioms guard_run
#print axioms raw_run
#print axioms micro_run
#print axioms segment
#print axioms lifted
#print axioms Works.machine
end TensorTotal
