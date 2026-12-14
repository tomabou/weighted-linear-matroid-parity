import QuadDetCompiler

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
A register-level, size-indexed straight-line compiler for shared circuits.
There is no primitive for linear forms, matrix entries, or free scalar
constants. Every emitted gate is one actual ParityCode instruction.
-/
namespace TensorTape
open Lean.Grind ParityCode ParityRectRun ParityMachine

inductive Gate where
  | one
  | plus (i j : Nat)
  | minus (i j : Nat)
  | times (i j : Nat)
  | inv (i : Nat)

def instr (d : Nat) : Gate → Inst
  | .one => .one (.reg d)
  | .plus i j => .plus (.reg d) (.reg i) (.reg j)
  | .minus i j => .minus (.reg d) (.reg i) (.reg j)
  | .times i j => .prod (.reg d) (.reg i) (.reg j)
  | .inv i => .inv (.reg d) (.reg i)

def emit : Nat → List Gate → Program
  | _, [] => []
  | d, g::gs => instr d g :: emit (d+1) gs

theorem emitted (n : Nat) (p : List Gate) : (emit n p).length = p.length := by
  induction p generalizing n with
  | nil => rfl
  | cons g gs ih => simp [emit,ih]

variable {F P I J K T : Type} [Field F] [DecidableEq F]

def eval (m : Nat → F) : Gate → Option F
  | .one => some 1
  | .plus i j => some (m i + m j)
  | .minus i j => some (m i - m j)
  | .times i j => some (m i * m j)
  | .inv i => if m i = 0 then none else some (m i)⁻¹

def run : List Gate → Nat → (Nat → F) → Option (Nat → F)
  | [], _, m => some m
  | g::gs, k, m => (eval m g).bind fun v => run gs (k+1) (put m k v)

theorem concat {a b : List Gate} {k : Nat} {m l y : Nat → F}
    (ha : run a k m = some l) (hb : run b (k+a.length) l = some y) :
    run (a++b) k m = some y := by
  induction a generalizing k m with
  | nil => cases ha; exact hb
  | cons g gs ih =>
    rw [run] at ha
    rw [List.cons_append,run]
    cases z : eval m g with
    | none => simp [z] at ha
    | some v =>
      rw [z,Option.bind_some] at ha
      rw [Option.bind_some]
      exact ih ha (by rw [List.length_cons,Nat.add_comm gs.length,←Nat.add_assoc] at hb; exact hb)

theorem keep {p : List Gate} {k i : Nat} {m y : Nat → F}
    (h : run p k m = some y) (hi : i < k) : y i = m i := by
  induction p generalizing k m with
  | nil => cases h; rfl
  | cons g gs ih =>
    rw [run] at h
    cases z : eval m g with
    | none => simp [z] at h
    | some v =>
      rw [z,Option.bind_some] at h
      exact (ih h (by omega)).trans (by simp [put,Nat.ne_of_lt hi])

variable [IntModule P] [LE P] [DecidableLE P]

theorem single (sc : Scalars P) (u : Input F P) {x : Ctrl F P} {front back : Program}
    {k : Nat} {g : Gate} {v : F} (pc : x.pc = front.length) (h : eval x.field g = some v) :
    code (front ++ instr k g :: back) sc u x = .step (fld x (x.pc+1) k v) := by
  rw [code,QuadDetCompiler.fetch pc]
  cases g <;> simp [eval] at h
  all_goals try subst v; rfl
  next i =>
    obtain ⟨ne,rfl⟩ := h
    simp [instr,decode,Adr.atReg,ne,fld]

theorem execute (sc : Scalars P) (u : Input F P) {front back : Program}
    {p : List Gate} {k : Nat} {x : Ctrl F P} {m : Nat → F}
    (pc : x.pc = front.length) (ok : run p k x.field = some m) :
    ∃ y, Segment (code (front ++ emit k p ++ back) sc u) x y p.length ∧
      y.pc = x.pc+p.length ∧ y.field = m ∧ y.index = x.index ∧
      y.result = x.result ∧ y.value = x.value := by
  induction p generalizing k x front with
  | nil => cases ok; exact ⟨x,.stay _,rfl,rfl,rfl,rfl,rfl⟩
  | cons g gs ih =>
    rw [run] at ok
    cases h : eval x.field g with
    | none => simp [h] at ok
    | some v =>
      rw [h,Option.bind_some] at ok
      let z := fld x (x.pc+1) k v
      have e : z.pc = (front ++ [instr k g]).length := by simp [z,fld,pc]
      obtain ⟨y,s,ep,em,ei,er,ev⟩ := ih e ok
      refine ⟨y,?_,?_,em,ei,er,ev⟩
      · simp only [emit,List.length_cons,List.append_assoc,List.cons_append,List.nil_append] at s ⊢
        exact .go (single sc u pc h) s
      · rw [ep,List.length_cons]
        change x.pc+1+_ = _
        omega

/-- The output can name any previously available register. In particular
an input projection costs no operations and copies no field value. -/
structure Circuit (I J : Type) where
  gen : (I → Nat) → Nat → List Gate
  ref : (I → Nat) → Nat → J → Nat
  fee : Nat
  count : ∀ s k, (gen s k).length = fee

def Live (D : I → Prop) (s : I → Nat) (k : Nat) (m : Nat → F) (a : I → F) : Prop :=
  ∀ i, D i → s i < k ∧ m (s i) = a i

def Realizes (c : Circuit I J) (D : I → Prop) (E : J → Prop)
    (f : (I → F) → J → F) : Prop :=
  ∀ (s : I → Nat) (k : Nat) (m : Nat → F) (a : I → F), Live D s k m a →
    ∃ y, run (c.gen s k) k m = some y ∧ Live E (c.ref s k) (k+c.fee) y (f a)

theorem Realizes.machine {c : Circuit I J} {D : I → Prop} {E : J → Prop}
    {f : (I → F) → J → F} (h : Realizes c D E f)
    (sc : Scalars P) (u : Input F P) {front back : Program}
    {s : I → Nat} {k : Nat} {x : Ctrl F P} {a : I → F}
    (pc : x.pc = front.length) (aok : Live D s k x.field a) :
    ∃ y, Segment (code (front ++ emit k (c.gen s k) ++ back) sc u) x y c.fee ∧
      Live E (c.ref s k) (k+c.fee) y.field (f a) ∧
      y.pc = x.pc+c.fee ∧ y.index = x.index ∧ y.result = x.result ∧ y.value = x.value := by
  obtain ⟨m,ok,out⟩ := h _ _ _ _ aok
  obtain ⟨y,seg,ep,em,ei,er,ev⟩ := execute sc u (back:=back) pc ok
  rw [c.count] at seg ep
  exact ⟨y,seg,em.symm ▸ out,ep,ei,er,ev⟩

def seq (a : Circuit I J) (b : Circuit J K) : Circuit I K where
  gen s k := a.gen s k ++ b.gen (a.ref s k) (k+a.fee)
  ref s k := b.ref (a.ref s k) (k+a.fee)
  fee := a.fee+b.fee
  count s k := by simp [a.count,b.count]

theorem Realizes.seq {a : Circuit I J} {b : Circuit J K}
    {D : I → Prop} {E : J → Prop} {G : K → Prop} {f : (I → F) → J → F}
    {g : (J → F) → K → F} (ha : Realizes a D E f) (hb : Realizes b E G g) :
    Realizes (TensorTape.seq a b) D G (fun x => g (f x)) := by
  intro s k m x live
  obtain ⟨l,u,v⟩ := ha s k m x live
  obtain ⟨y,w,z⟩ := hb _ _ _ _ v
  refine ⟨y,concat u (by rw [a.count]; exact w),?_⟩
  rw [Nat.add_assoc] at z
  exact z

def rewire (a : Circuit I J) (f : K → J) : Circuit I K where
  gen := a.gen
  ref s k i := a.ref s k (f i)
  fee := a.fee
  count := a.count

theorem Realizes.rewire {a : Circuit I J} {D : I → Prop} {E : J → Prop} {G : K → Prop}
    {f : (I → F) → J → F} (ha : Realizes a D E f) (g : K → J)
    (hg : ∀ i, G i → E (g i)) :
    Realizes (TensorTape.rewire a g) D G (fun x i => f x (g i)) := by
  intro s k m x live
  obtain ⟨l,u,v⟩ := ha s k m x live
  exact ⟨l,u,fun i hi => v _ (hg i hi)⟩

def gather [DecidableEq T] (c : T → Circuit I J) : List T → Circuit I (T × J)
  | [] => ⟨fun _ _ => [],fun _ _ _ => 0,0,fun _ _ => rfl⟩
  | t::ts =>
    let b := gather c ts
    ⟨fun s k => (c t).gen s k ++ b.gen s (k+(c t).fee),
      fun s k i => if i.1 = t then (c t).ref s k i.2 else b.ref s (k+(c t).fee) i,
      (c t).fee + b.fee,fun s k => by simp [(c t).count,b.count]⟩

theorem gather_ok [DecidableEq T] (ts : List T) (c : T → Circuit I J)
    (D : I → Prop) (E : J → Prop) (f : T → (I → F) → J → F)
    (hc : ∀ i ∈ ts, Realizes (c i) D E (f i)) :
    Realizes (gather c ts) D (fun i => i.1 ∈ ts ∧ E i.2) (fun a i => f i.1 a i.2) := by
  induction ts with
  | nil => exact fun _ _ m _ _ => ⟨m,rfl,fun i hi => (List.not_mem_nil hi.1).elim⟩
  | cons t ts ih =>
    intro s k m a live
    obtain ⟨l,u,v⟩ := hc t List.mem_cons_self s k m a live
    have later : Live D s (k+(c t).fee) l a := by
      intro i hi
      obtain ⟨small,e⟩ := live i hi
      exact ⟨by omega,(keep u small).trans e⟩
    obtain ⟨y,w,z⟩ := ih (fun i h => hc i (List.mem_cons_of_mem _ h)) _ _ _ _ later
    refine ⟨y,?_,?_⟩
    · rw [gather]
      exact concat u (by rw [(c t).count]; exact w)
    rintro ⟨i,j⟩ ⟨hi,hj⟩
    simp only [gather]
    by_cases e : i=t
    · subst i
      rw [if_pos rfl]
      obtain ⟨small,r⟩ := v j hj
      exact ⟨by omega,(keep w small).trans r⟩
    rw [if_neg e]
    have h := z (i,j) ⟨(List.mem_cons.mp hi).resolve_left e,hj⟩
    rw [Nat.add_assoc] at h
    exact h

theorem gather_le [DecidableEq T] (ts : List T) (c : T → Circuit I J) {n : Nat}
    (h : ∀ t ∈ ts, (c t).fee ≤ n) : (gather c ts).fee ≤ ts.length*n := by
  induction ts with
  | nil => simp [gather]
  | cons t ts ih =>
    simp only [gather,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih (fun i hi => h i (List.mem_cons_of_mem _ hi))) (h _ List.mem_cons_self)

#print axioms emitted
#print axioms concat
#print axioms keep
#print axioms single
#print axioms execute
#print axioms Realizes.machine
#print axioms Realizes.seq
#print axioms Realizes.rewire
#print axioms gather_ok
#print axioms gather_le
end TensorTape
