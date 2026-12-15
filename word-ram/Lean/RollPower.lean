import RollLayer
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
One *fixed* ParityCode instruction sequence performs an arbitrary number
of tensor-mode rotations. The exponent h, source pointers, and allocation
pointer are data, never parameters of the emitted program. There are no
free multiplication, transpose, or indexed-jump operations.
-/
namespace RollPower
open Lean.Grind ParityMachine ParityCode RollCode RollLoops RollScalar RollLayer

def loop (a b : Nat) (c : Map) :=
  Cmd.loop 4 3 (layer a b c ;;ₛ .atom (.dec 3))

def power (a b : Nat) (c : Map) :=
  (.atom .zero ;;ₛ .atom (.set 4 0)) ;;ₛ loop a b c

def program (a b : Nat) (c : Map) (pc : Nat) := emit (power a b c) pc

def pay (a b : Nat) (c : Map) : Nat → Nat → Nat
  | 0, _ => 1
  | h+1, u => (layerCost a b c (a^h*u)+1)+2+pay a b c h (b*u)

variable {F P : Type}

def modes (a b : Nat) (f : (Nat → F) → Nat → F) :
    Nat → Nat → (Nat → F) → (Nat → F)
  | 0, _, v => v
  | h+1, u, v => modes a b f h (b*u) (transform b (a^h*u) f v)

structure Start (x : Tape F) (a : Nat) (c : Map) (h u : Nat) (v : Nat → F) : Prop where
  low : limit a c ≤ x.ix 0
  dim : x.ix 1 = x.ix 0 + a^h*u
  space : x.ix 1 ≤ x.ix 2
  depth : x.ix 3 = h
  values : Holds x (a^h*u) v

variable [Field F] [DecidableEq F] {a b h u : Nat} {c : Map}
    {x y : Tape F} {f : (Nat → F) → Nat → F} {v : Nat → F}

structure Open (x : Tape F) (a : Nat) (c : Map) (h u : Nat) (v : Nat → F) : Prop
    extends Start x a c h u v where
  idZero : x.ix 4 = 0
  zero : x.mem 0 = 0

structure Result (x : Tape F) (a b : Nat) (c : Map) (f : (Nat → F) → Nat → F)
    (h u : Nat) (v : Nat → F) (y : Tape F) : Prop where
  low : limit a c ≤ y.ix 0
  dim : y.ix 1 = y.ix 0 + b^h*u
  space : y.ix 1 ≤ y.ix 2
  bump : x.ix 2 ≤ y.ix 2
  monotone : x.ix 0 ≤ y.ix 0
  depth : y.ix 3 = 0
  idZero : y.ix 4 = 0
  zero : y.mem 0 = 0
  fixed : ∀ i, 7+a ≤ i → y.ix i = x.ix i
  stable : ∀ i, limit a c ≤ i → i < x.ix 2 → y.mem i = x.mem i
  output : Holds y (b^h*u) (modes a b f h u v)

def down (y : Tape F) := act y (.dec 3)

omit [DecidableEq F] in
theorem prepare (s : Open x a c (h+1) u v) : Source x a (a^h*u) c v := by
  have eq : a^(h+1)*u = a*(a^h*u) := by rw [Nat.pow_succ',Nat.mul_assoc]
  exact ⟨s.zero,s.low,by rw [s.dim,eq],s.space,by rw [←eq];exact s.values⟩

omit [DecidableEq F] in
theorem proceed (s : Open x a c (h+1) u v) (r : Finished x a b (a^h*u) c f v y) :
    Open (down y) a c h (b*u) (transform b (a^h*u) f v) := by
  have eq : a^h*(b*u) = b*(a^h*u) := Nat.mul_left_comm _ _ _
  have lo := s.low
  have dim := s.dim
  have space := s.space
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,r.zero⟩
  · simp only [down,act,setI,put,show (0:Nat) ≠ 3 by decide,if_false,r.start];omega
  · simp [down,act,setI,put,r.start,r.endPtr,eq]
  · change y.ix 1 ≤ y.ix 2; rw [r.fresh]; exact Nat.le_refl _
  · simp [down,act,setI,put,r.keep 3 (Or.inl rfl),s.depth]
  · rw [eq]
    exact r.output
  · exact (r.keep 4 (Or.inr (Or.inl rfl))).trans s.idZero

theorem execute_loop (pa : 0<a) (pb : 0<b) (law : Law a b c f)
    (s : Open x a c h u v) :
    ∃ y, Runs (loop a b c) x y (pay a b c h u) ∧ Result x a b c f h u v y := by
  induction h generalizing x u v with
  | zero =>
    have done : x.ix 3 ≤ x.ix 4 := by rw [s.depth,s.idZero];exact Nat.le_refl _
    refine ⟨x,⟨_,.stop done,Nat.le_refl _⟩,s.low,?_,s.space,Nat.le_refl _,Nat.le_refl _,s.depth,
      s.idZero,s.zero,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
    · simpa using s.dim
    · simpa [modes] using s.values
  | succ h ih =>
    obtain ⟨y,⟨j,run,lim⟩,r⟩ := rotate pa pb law (prepare s)
    obtain ⟨z,⟨k,tail,bound⟩,t⟩ := ih (proceed s r)
    have go : x.ix 4 < x.ix 3 := by rw [s.depth,s.idZero];omega
    have now := Eval.again go (run.seq (.atom _ (.dec 3))) tail
    have endY : x.ix 2 ≤ (down y).ix 2 := by
      change x.ix 2 ≤ y.ix 2
      rw [r.fresh,r.endPtr]
      omega
    have monotone : x.ix 0 ≤ z.ix 0 := by
      apply Nat.le_trans _ t.monotone
      change x.ix 0 ≤ y.ix 0
      have space := s.space
      have dim := s.dim
      rw [r.start]
      omega
    refine ⟨z,⟨_,now,by rw [pay];omega⟩,t.low,?_,t.space,Nat.le_trans endY t.bump,monotone,t.depth,
      t.idZero,t.zero,?_,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_assoc]
      exact t.dim
    · intro i hi
      rw [t.fixed i hi]
      have ne : i ≠ 3 := by omega
      simpa only [down,act,setI,put,ne,if_false] using r.keep i (Or.inr (Or.inr hi))
    · intro i low lt
      exact (t.stable i low (Nat.lt_of_lt_of_le lt endY)).trans (r.stable i low (Or.inl lt))
    · rw [Nat.pow_succ,Nat.mul_assoc,modes]
      exact t.output

theorem execute (pa : 0<a) (pb : 0<b) (law : Law a b c f) (s : Start x a c h u v) :
    ∃ y, Runs (power a b c) x y (2+pay a b c h u) ∧ Result x a b c f h u v y := by
  let z := act (act x .zero) (.set 4 0)
  have start : Open z a c h u v := by
    refine ⟨⟨s.low,s.dim,s.space,s.depth,?_⟩,rfl,?_⟩
    · intro i hi
      have lo := s.low
      unfold limit at lo
      have ne : x.ix 0+i ≠ 0 := by omega
      simpa only [z,act,setI,setF,put,show (0:Nat) ≠ 4 by decide,ne,if_false] using s.values i hi
    · simp [z,act,setI,setF,put];grind
  obtain ⟨y,e,r⟩ := execute_loop pa pb law start
  refine ⟨y,((Runs.atom _ .zero).seq (Runs.atom _ (.set 4 0))).seq e,
    r.low,r.dim,r.space,r.bump,r.monotone,r.depth,r.idZero,r.zero,?_,?_,r.output⟩
  · intro i hi
    rw [r.fixed _ hi]
    simp only [z,act,setI,put,show i ≠ 4 by omega,if_false]
    rfl
  · intro i lo hi
    rw [r.stable i lo hi]
    unfold limit at lo
    simp only [z,act,setI,setF,put,show i ≠ 0 by omega,if_false]

def rate (a b : Nat) (c : Map) := a + 9 + ((a+a*a+2)+(rowCost a b c+a+2))

theorem perLayer (a b : Nat) (c : Map) {L : Nat} (p : 0<L) :
    layerCost a b c L + 1 + 2 ≤ rate a b c * L := by
  have room := Nat.le_mul_of_pos_right (a+9) p
  unfold layerCost RollCursors.setupCost sweepCost rate
  rw [Nat.add_mul (a+9), Nat.add_mul (a+a*a+2),Nat.mul_comm (a+a*a+2) L,
    Nat.mul_comm (rowCost a b c+a+2) L]
  omega

theorem scale {a b h u : Nat} (le : a≤b) :
    a^h*u ≤ b^h*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)

theorem charged (pa : 0<a) (pb : 0<b) (pu : 0<u) (c : Map) (h : Nat) :
    pay a b c h u ≤ rate a b c * (h+1) * ((max a b)^h*u) := by
  induction h generalizing u with
  | zero =>
    rw [pay,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
    exact Nat.le_trans (by unfold rate;omega : 1 ≤ rate a b c) (Nat.le_mul_of_pos_right _ pu)
  | succ h ih =>
    have p : 0 < max a b := Nat.lt_of_lt_of_le pa (Nat.le_max_left _ _)
    have one : a^h*u ≤ (max a b)^(h+1)*u := Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_max_left _ _) _)
        (Nat.pow_le_pow_right p (Nat.le_succ _)))
    have two : (max a b)^h*(b*u) ≤ (max a b)^(h+1)*u := by
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
    have d := Nat.le_trans (perLayer a b c (Nat.mul_pos (Nat.pow_pos pa) pu))
      (Nat.mul_le_mul_left (rate a b c) one)
    have e := Nat.le_trans (ih (Nat.mul_pos pb pu)) (Nat.mul_le_mul_left _ two)
    rw [pay,Nat.mul_succ (rate a b c) (h+1),Nat.add_mul]
    omega

theorem machine {P : Type} [IntModule P] [LE P] [DecidableLE P]
    (pa : 0<a) (pb : 0<b) (pu : 0<u) (law : Law a b c f) (s : Start x a c h u v)
    (sc : Scalars P) (input : Input F P) (base : Ctrl F P) (front back : Program) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ program a b c front.length ++ back) sc input)
      (pack base x front.length) (pack base y (front.length+size (power a b c))) j ∧
      j ≤ 2+rate a b c * (h+1) * ((max a b)^h*u) ∧ Result x a b c f h u v y := by
  obtain ⟨y,e,r⟩ := execute pa pb law s
  obtain ⟨j,seg,lim⟩ := RollCode.bounded sc input e base front back
  exact ⟨y,j,seg,Nat.le_trans lim (Nat.add_le_add_left (charged pa pb pu c h) _),r⟩

#print axioms execute
#print axioms charged
#print axioms machine
end RollPower
