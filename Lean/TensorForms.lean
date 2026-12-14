import TensorTape

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Linear forms with bounded signed integer numerators and one common
denominator. All constants are synthesized; inversion may abort on the
machine, so the nonzero condition is proved before each use.
-/
namespace TensorForms
open Lean.Grind TensorTape ParityBridge ParityMachine

attribute [local instance] Semiring.natCast Ring.intCast
variable {F I T : Type} [Field F] [DecidableEq F]

abbrev Scalar (I : Type) := Circuit I Unit
abbrev Computes (a : Scalar I) (D : I → Prop) (f : (I → F) → F) :=
  Realizes a D (fun _ => True) (fun x _ => f x)

def lit : Scalar I :=
  ⟨fun _ _ => [.one],fun _ k _ => k,1,fun _ _ => rfl⟩
def var (i : I) : Scalar I :=
  ⟨fun _ _ => [],fun s _ _ => s i,0,fun _ _ => rfl⟩

def bin (a b : Scalar I) (op : Nat → Nat → Gate) : Scalar I where
  gen s k := a.gen s k ++ b.gen s (k+a.fee) ++ [op (a.ref s k ()) (b.ref s (k+a.fee) ())]
  ref _ k _ := k+a.fee+b.fee
  fee := a.fee+b.fee+1
  count s k := by simp [a.count,b.count,Nat.add_assoc]

variable {D : I → Prop} {a b : Scalar I} {f g : (I → F) → F}

theorem lit_ok : Computes (I:=I) (F:=F) lit D (fun _ => 1) := by
  intro s k m x _
  exact ⟨_,rfl,fun _ _ => ⟨Nat.lt_succ_self _,by simp [lit,put]⟩⟩

theorem var_ok {i : I} (hi : D i) : Computes (F:=F) (var i) D (fun x => x i) := by
  intro s k m x hx
  exact ⟨m,rfl,fun _ _ => hx i hi⟩

theorem bin_ok (ha : Computes a D f) (hb : Computes b D g) (op : Nat → Nat → Gate)
    (v : (I → F) → F)
    (hop : ∀ x (m : Nat → F) i j, m i = f x → m j = g x → eval m (op i j) = some (v x)) :
    Computes (bin a b op) D v := by
  intro s k m x hx
  obtain ⟨l,u,p⟩ := ha s k m x hx
  have later : Live D s (k+a.fee) l x := by
    intro i hi
    obtain ⟨small,e⟩ := hx i hi
    exact ⟨by omega,(keep u small).trans e⟩
  obtain ⟨y,w,q⟩ := hb s _ _ _ later
  have both : run (a.gen s k ++ b.gen s (k+a.fee)) k m = some y :=
    concat u (by rw [a.count];exact w)
  have h := hop x y _ _ ((keep w (p () trivial).1).trans (p () trivial).2) (q () trivial).2
  refine ⟨put y (k+a.fee+b.fee) (v x),?_,?_⟩
  · apply concat both
    rw [List.length_append,a.count,b.count,←Nat.add_assoc,run,h,Option.bind_some,run]
  intro i _
  simp only [bin]
  exact ⟨by omega,by simp [put]⟩

theorem add_ok (ha : Computes a D f) (hb : Computes b D g) :
    Computes (bin a b .plus) D (fun x => f x + g x) :=
  bin_ok ha hb _ _ (by intros; simp only [eval]; congr 2 <;> assumption)

theorem sub_ok (ha : Computes a D f) (hb : Computes b D g) :
    Computes (bin a b .minus) D (fun x => f x - g x) :=
  bin_ok ha hb _ _ (by intros; simp only [eval]; congr 2 <;> assumption)

theorem mul_ok (ha : Computes a D f) (hb : Computes b D g) :
    Computes (bin a b .times) D (fun x => f x * g x) :=
  bin_ok ha hb _ _ (by intros; simp only [eval]; congr 2 <;> assumption)

def nat : Nat → Scalar I
  | 0 => bin lit lit .minus
  | n+1 => bin (nat n) lit .plus

theorem nat_ok (n : Nat) : Computes (I:=I) (F:=F) (nat n) D (fun _ => (n:F)) := by
  induction n with
  | zero =>
    have eq : (fun _ : I → F => ((0:Nat):F)) = fun _ => (1:F)-1 := by
      funext; rw [Semiring.natCast_zero]; grind
    rw [eq]
    exact sub_ok lit_ok lit_ok
  | succ n ih =>
    simp only [Semiring.natCast_succ]
    exact add_ok ih lit_ok

theorem nat_fee (n : Nat) : (nat (I:=I) n).fee = 2*n+3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (nat (I:=I) n).fee+1+1 = _
    omega

structure Signed (cap : Nat) where
  pos : Fin (cap+1)
  neg : Fin (cap+1)

variable {cap : Nat}

def num (a : Signed cap) : Int := a.pos.val - (a.neg.val:Int)
def value (L : Nat) (a : Signed cap) : F := (num a : F)*(L:F)⁻¹

def rat (L : Nat) (a : Signed cap) : Scalar I :=
  bin (bin (nat a.pos.val) (nat a.neg.val) .minus)
    (bin (nat L) lit (fun i _ => .inv i)) .times

theorem rat_ok {L : Nat} (nz : (L:F) ≠ 0) (u : Signed cap) :
    Computes (I:=I) (F:=F) (rat L u) D (fun _ => value L u) := by
  simp only [rat,value,num,Ring.intCast_sub,Ring.intCast_natCast]
  apply mul_ok (sub_ok (nat_ok _) (nat_ok _))
  exact bin_ok (nat_ok L) lit_ok _ _ (by
    intro _ m i _ e _
    simp [eval,e,nz])

def scaleFee (cap L : Nat) := 4*cap+2*L+15

theorem rat_fee (L : Nat) (a : Signed cap) :
    (rat (I:=I) L a).fee ≤ scaleFee cap L := by
  simp only [rat,bin,lit,nat_fee,scaleFee]
  have := a.pos.isLt
  have := a.neg.isLt
  omega

def form (L : Nat) (w : T → Signed cap) (idx : T → I) : List T → Scalar I
  | [] => nat 0
  | x::xs => bin (bin (rat L (w x)) (var (idx x)) .times) (form L w idx xs) .plus

theorem form_ok {L : Nat} (nz : (L:F) ≠ 0) (w : T → Signed cap)
    (idx : T → I) (xs : List T) (inside : ∀ i ∈ xs, D (idx i)) :
    Computes (F:=F) (form L w idx xs) D
      (fun x => lin xs (fun i => value L (w i) * x (idx i))) := by
  induction xs with
  | nil => simpa only [form,lin,List.map_nil,List.sum_nil,Semiring.natCast_zero] using (nat_ok (D:=D) (F:=F) 0)
  | cons i xs ih =>
    simp only [form,cons_lin]
    exact add_ok (mul_ok (rat_ok nz _) (var_ok (inside i List.mem_cons_self)))
      (ih (fun j hj => inside j (List.mem_cons_of_mem _ hj)))

def formFee (cap L n : Nat) := (scaleFee cap L+2)*n+3

theorem form_fee (L : Nat) (w : T → Signed cap) (idx : T → I) (xs : List T) :
    (form L w idx xs).fee ≤ formFee cap L xs.length := by
  induction xs with
  | nil => simp [form,formFee,nat_fee]
  | cons i xs ih =>
    have h := rat_fee (I:=I) L (w i)
    change (rat (I:=I) L (w i)).fee+0+1+(form L w idx xs).fee+1 ≤ _
    rw [List.length_cons,formFee,Nat.mul_succ]
    unfold formFee at ih
    omega

def tabulate [DecidableEq T] (xs : List T) (w : T → Scalar I) : Circuit I T :=
  rewire (gather w xs) (fun i => (i,()))

theorem tabulate_ok [DecidableEq T] (xs : List T) (w : T → Scalar I)
    (f : T → (I → F) → F) (h : ∀ i ∈ xs, Computes (w i) D (f i)) :
    Realizes (tabulate xs w) D (fun i => i ∈ xs) (fun x i => f i x) :=
  (gather_ok xs w D (fun _ => True) (fun i x _ => f i x) h).rewire
    _ (fun _ hi => ⟨hi,trivial⟩)

theorem tabulate_fee [DecidableEq T] (xs : List T) (w : T → Scalar I) {n : Nat}
    (h : ∀ i ∈ xs, (w i).fee ≤ n) :
    (tabulate xs w).fee ≤ xs.length*n := gather_le xs w h

#print axioms lit_ok
#print axioms var_ok
#print axioms bin_ok
#print axioms add_ok
#print axioms sub_ok
#print axioms mul_ok
#print axioms nat_ok
#print axioms nat_fee
#print axioms rat_ok
#print axioms rat_fee
#print axioms form_ok
#print axioms form_fee
#print axioms tabulate_ok
#print axioms tabulate_fee
end TensorForms
