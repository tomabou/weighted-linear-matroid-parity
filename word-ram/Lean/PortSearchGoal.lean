import PortWrite

/-!
The initial representation, perturbation, cost reductions, terminal
projection and output are now contiguous finite code. The missing part
is a uniform search implementation at PC 87 with proof of termination
at PC 22, the stated time bound, and a valid terminal table.
-/
namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun
open SinglePortStart ParityPad ParityBridge ParityLayout ParityBud ParityTerminal
open ParityPrice (Lex tag)
open ParityPriceDigits (count)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) (u : Input F P) {x : Ctrl F P}

structure Begin (x : Ctrl F P) : Prop where
  pc : x.pc = 87
  mem : Resident sc u x
  prices : Written sc u x (grand u)
  ready : ParityInit.Valid (augmented u) u.rows (ends (ordinary u ++ units u))
    (stored x) (table u x)

/-- All launch pairs retired; the remaining columns are still named
    as in the original augmented matrix. -/
structure End (x : Ctrl F P) : Prop where
  pc : x.pc = 22
  width : x.index 1 = u.g
  zero : x.index 2 = 0
  count : x.index 4 = u.g + u.m/2
  empty : x.result = []
  certificate : Nonempty (Cert (augmented u) u.rows (ordinary u) (tagged sc u)
    (selected u x.field) Nat)

omit [DecidableEq F] in
def retire {B : Pairs Nat} (even : u.m%2 = 0)
    (z : Cert (augmented u) u.rows (ordinary u) (tagged sc u) B Nat) :
    Cert (matrix u) u.rows (ordinary u) (tagged sc u) B Nat := by
  have p := ends_perm z.part
  rw [ends_append] at p
  have low : ends B ⊆ ends (ordinary u) :=
    fun _ he => p.mem_iff.mpr (List.mem_append_left _ he)
  have col (j : Nat) (hj : j ∈ ends B ++ ends z.N) : j < u.n + u.m := by
    have hj' := p.mem_iff.mpr hj
    rw [ordinaryLabels u even] at hj'
    exact List.mem_range.mp hj'
  have repr : Represents (matrix u) u.rows (ends B) (ends z.N)
      (dr (z.cs.map z.t)) (dc (z.cs.map z.t)) z.M z.K := by
    refine ⟨z.repr.pivot,z.repr.solve,?_⟩
    intro r hr y hy
    have old := z.repr.real r hr y hy
    rw [augmented,ite_eq_left (col _ (List.mem_append_right _ hy))] at old
    apply Eq.trans _ old
    apply congr_lin
    intro i hi
    rw [augmented,ite_eq_left (col _ (List.mem_append_left _ hi))]
  exact {z with feasible := (retains u even low).mp z.feasible, repr := repr}

theorem exitOfEnd (even : u.m%2 = 0) (z : End sc u x) : Exit sc u x := by
  obtain ⟨w⟩ := z.certificate
  refine ⟨z.pc,z.width,z.zero,z.count,z.empty,⟨?_⟩⟩
  apply ParityUnperturb.project (ParityPrice.drop P) (retire sc u even w)
  intro e he
  change fullCost u sc e = SinglePortStart.cost u sc e
  exact ite_eq_right (apart u even e he)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem pricesLoaded (legal : u.Legal) (even : u.m%2=0) (h : Loaded sc u x) :
    ∃ y t, Segment (runS tail sc u) x y t ∧ t ≤ 40*u.m*u.n ∧ Begin sc u y := by
  obtain ⟨a,p,ha⟩ := priceStart tail sc h
  obtain ⟨y,t,q,ht,pc,mem,w⟩ := allPrices tail sc ha (grand u) (Nat.zero_add _)
  refine ⟨_,_,join p q,?_,pc,mem,w,?_⟩
  · have := legal.1
    have := legal.2.1
    have hle : u.n ≤ u.m*u.n := by
      simpa using Nat.mul_le_mul_right u.n (show 1 ≤ u.m from legal.1)
    rw [Nat.mul_assoc]
    unfold grand count at ht
    unfold Input.n at *
    omega
  · exact valid sc (x:={y with pc:=63}) mem even w

theorem fullStartup (legal : u.Legal) (even : u.m%2=0) :
    ∃ y t, Segment (runS tail sc u) u.start y t ∧
      t ≤ 32*u.m*u.n + (6*(u.m/2)+7*u.g+10) + (16*grand u+7) ∧ Begin sc u y := by
  obtain ⟨a,r,v,hr,h⟩ := boot (priceCode tail) sc legal even
  obtain ⟨b,p,hb⟩ := priceStart tail sc h
  obtain ⟨y,t,q,ht,pc,mem,w⟩ := allPrices tail sc hb (grand u) (Nat.zero_add _)
  exact ⟨_,_,join v (join p q),by omega,pc,mem,w,valid sc (x:={y with pc:=63}) mem even w⟩

def SearchSpec (k C : Nat) : Prop :=
  ∀ x : Ctrl F P, Begin sc u x →
    ∃ t y, Segment (runS tail sc u) x y t ∧ End sc u y ∧
      t^(2*k) ≤ (C*u.m)^(2*k)*u.n^(5*k+2)

theorem loadedOfSearch {k C : Nat} (legal : u.Legal) (even : u.m%2=0)
    (search : SearchSpec tail sc u k C) :
    LoadedSpec (priceCode tail) sc u k (2*(C+40)) := by
  intro x hx
  obtain ⟨a,p,v,hp,ha⟩ := pricesLoaded tail sc u legal even hx
  obtain ⟨t,y,w,hy,ht⟩ := search a ha
  exact ⟨_,_,join v w,exitOfEnd sc u even hy,
    chargeMN (Nat.lt_of_lt_of_le legal.1 legal.2.1) ht (by omega)⟩

def SearchCore : Prop :=
  ∀ k : Nat, 0 < k → ∃ (tail : Program) (C : Nat),
    ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
       [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
       (sc : Scalars P) (u : Input F P), u.Legal → u.m % 2 = 0 → SearchSpec tail sc u k C

theorem loadedOfCore (engine : SearchCore) : LoadedCore := by
  intro k hk
  obtain ⟨b,C,run⟩ := engine k hk
  refine ⟨priceCode b,2*(C+40),?_⟩
  intro F P _ _ _ _ _ _ _ _ _ _ sc u h e
  exact loadedOfSearch b sc u h e (run F P sc u h e)

theorem searchGoal (engine : SearchCore) : FiveMachine.Goal :=
  loadedGoal (loadedOfCore engine)

#print axioms fullStartup
#print axioms exitOfEnd
#print axioms searchGoal
end PortController

