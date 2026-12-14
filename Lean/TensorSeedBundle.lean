import TensorSeedCast

/-!
Quantifier-level interface for a dimension-indexed matrix multiplication
subroutine. One body, output map and instruction bound work over all
fields. Register addresses and dimensions are fixed *before* the body
is chosen, unlike the fixed-program quantifier of FiveMachine.Goal.
-/
namespace TensorSeedBundle
open Lean.Grind TensorSeed TensorSeedCast TensorTape TensorBlocks TensorCertificate
  TensorKernel TensorUniform TensorAVZ ParityCode ParityRectRun

variable {q e k : Nat} {sh : Shape} {w : Nat → Nat}

theorem convert (h : Exact sh q e) : RankInput sh q e := by
  intro p _
  obtain ⟨C,get⟩ := h
  refine ⟨C,?_⟩
  intro B
  obtain ⟨t,shape,big,⟨denom,eq⟩,bound⟩ := get B
  refine ⟨t,shape,big,by rw [denom];decide,fun _ => denom,?_,bound⟩
  intro z hz x hx y hy
  obtain ⟨j,hj⟩ := eq z hz x hx y hy
  rw [hj]
  simp

theorem external (h : Both k) : External k :=
  ⟨convert (rectangle h.1),convert (square h.2)⟩

theorem pure_family (h : Exact sh q e) (hq : 0 < q) (room : 2*q+1 ≤ e) :
    ∃ a : Family q e (middle sh), a.other = [] ∧ a.default.tab.L = 1 := by
  obtain ⟨C,get⟩ := h
  obtain ⟨t,shape,big,⟨denom,eq⟩,rank⟩ := get (max C (2^q))
  obtain ⟨c,large⟩ := Nat.max_le.mp big
  let one : Branch q e (middle sh) 0 :=
    ⟨t,large,absorb (by omega) c rank,fits shape,eq,by rw [denom];decide,fun _ => denom⟩
  refine ⟨⟨hq,room,one,[],?_⟩,rfl,denom⟩
  intro p prime dvd
  change p ∣ t.L at dvd
  rw [denom] at dvd
  have := Nat.dvd_one.mp dvd
  have := prime.1
  omega

theorem pair (hk : 0 < k) (h : Both k) :
    ∃ a : Kernels k, a.rect.other = [] ∧ a.rect.default.tab.L = 1 ∧
      a.square.other = [] ∧ a.square.default.tab.L = 1 := by
  obtain ⟨r,r0,r1⟩ := pure_family (rectangle h.1) (by omega) (by omega)
  obtain ⟨s,s0,s1⟩ := pure_family (square h.2) (by omega) (by omega)
  exact ⟨⟨r,s⟩,r0,r1,s0,s1⟩

def Subroutine (q e : Nat) (w : Nat → Nat) : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ N m u n : Nat, 0 < N → m ≤ N → u ≤ w N → n ≤ N →
    ∀ (k origin : Nat) (s : Slot → Nat), ∃ (body : Program) (out : Cell → Nat) (span : Nat),
      body.length^q ≤ C^q*N^e ∧ span^q ≤ C^q*N^e ∧
      ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
        (sc : Scalars P) (input : Input F P) (front back : Program) (x : Ctrl F P) (v : Data F),
        front.length = origin → x.pc = origin → Live (domain m u n) s k x.field v →
        ∃ y j, Segment (code (front ++ body ++ back) sc input) x y j ∧
          j^q ≤ C^q*N^e ∧ y.pc = origin+body.length ∧
          Live (fun z => z ∈ grid m n) out (k+span) y.field (product u v) ∧
          (∀ i, i < k → y.field i = x.field i) ∧
          y.index = x.index ∧ y.result = x.result ∧ y.value = x.value

theorem machine (a : Family q e w) : Subroutine q e w := by
  let r := coeffMerge a.default a.other
  let C := 5*r+1
  refine ⟨C,by unfold C;omega,?_⟩
  intro N m u n hn hm hu hw k origin s
  let kernel := plan a m u n N
  refine ⟨codeFor a m u n N s k origin,kernel.ref s k,kernel.fee,?_,?_,?_⟩
  · refine Nat.le_trans (code_bound a hn hm hw s k origin)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ _))
    exact Nat.le_succ _
  · refine Nat.le_trans (merge_bound a.default a.other a.positive a.room hn hm hw)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ _))
    change r ≤ C
    unfold C
    omega
  intro F P _ _ _ _ _ sc input front back x v location pc live
  subst origin
  obtain ⟨y,j,seg,_,lim,fin,ok⟩ := TensorAVZ.run a hn hm hu hw sc input (back:=back) pc live
  refine ⟨y,j,seg,Nat.le_trans lim (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ _)),fin,ok⟩
  change 3*r ≤ C
  unfold C
  omega

theorem subroutines (hk : 0 < k) (h : Both k) :
    Subroutine (2*k) (4*k+1) FiveBound.width ∧ Subroutine (4*k) (9*k+2) id := by
  obtain ⟨a,_⟩ := pair hk h
  exact ⟨machine a.rect,machine a.square⟩

#print axioms convert
#print axioms external
#print axioms pure_family
#print axioms pair
#print axioms machine
#print axioms subroutines
end TensorSeedBundle
