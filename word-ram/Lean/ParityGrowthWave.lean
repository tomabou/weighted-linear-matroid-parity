import ParityGrowthEvent
import ParityPricePlain

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Every non-colliding event preserves integrality in the original
auxiliary unit. Only the last (two-sender) event needs extra precision.
No unbounded descending chain of auxiliary denominations is required.
-/
namespace ParityGrowthWave
open Lean.Grind ParityCode ParityPrice ParityGuard ParityGrowth ParityGrowthRun
  ParityPricePlain ParityCollision ParityBud ParityPriceOffset ParityProgressNext
  ParityGrowthEvent

variable {F P : Type} (u : Input F P) [IntModule P] [LE P] [DecidableLE P]
    [Field F] [DecidableEq F] (sc : Scalars P) {t : ParityInit.Table Nat F}
    {τ δ : Lex P} {h : Nat → Lex P} {s : State}

def Whole (sc : Scalars P) (x : Lex P) := ∃ z, ParityPriceRead.Enc sc x z

structure Exact (sc : Scalars P) (h : Nat → Lex P) (τ : Lex P) : Prop where
  values : ∀ i, Whole sc (h i)
  time : Whole sc τ

structure Form (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (h : Nat → Lex P) (τ : Lex P) : Prop where
  src : ∀ i, i/2 ∈ ids u → source t.B (i/2) = true →
    h i + τ = (base u sc t.B).h i
  ordinary : ∀ k ∈ ids u, source t.B k = false →
    h (2*k) + h (2*k+1) = (base u sc t.B).h (2*k)+(base u sc t.B).h (2*k+1)

omit [DecidableLE P] [Field F] [DecidableEq F] in
theorem combine {x y : Lex P} (a : Whole sc x) (b : Whole sc y) : Whole sc (x+y) := by
  obtain ⟨_,v⟩ := a
  obtain ⟨_,w⟩ := b
  exact ⟨_,ParityPriceRead.add sc v w⟩

omit [DecidableLE P] [Field F] [DecidableEq F] in
theorem after (a : Exact sc h τ) (d : Whole sc δ) :
    Exact sc (moved u t h s δ) (τ+δ) := by
  refine ⟨fun i => ?_,combine sc a.time d⟩
  change Whole sc (move ((frame u t.B h s).role i) (h i) δ)
  cases (frame u t.B h s).role i with
  | idle => exact a.values i
  | minus => exact combine sc (a.values i) d
  | plus =>
    rw [move,show h i - δ = h i + -δ by grind]
    obtain ⟨_,z⟩ := d
    exact combine sc (a.values i) ⟨_,ParityPriceRead.neg sc z⟩

omit [Field F] [DecidableEq F] in
theorem beginExact (B : List Nat) : Exact sc (base u sc B).h 0 := by
  refine ⟨fun i => ⟨_,ParityPriceDigits.encoded u sc B i⟩,⟨0,?_⟩⟩
  change (0:P)+0 = _
  rw [IntModule.zero_zsmul,AddCommMonoid.add_zero]

omit [Field F] [DecidableEq F] in
theorem beginForm (t : ParityInit.Table Nat F) :
    Form u sc t (base u sc t.B).h 0 :=
  ⟨fun _ _ _ => AddCommMonoid.add_zero _,fun _ _ _ => rfl⟩

theorem carry (f : Form u sc t h τ) (law : Law u t.B h (graph u t h τ) s) (δ : Lex P) :
    Form u sc t (moved u t h s δ) (τ+δ) := by
  refine ⟨?_,fun k hk z => (balanced u law δ k hk z).trans (f.ordinary k hk z)⟩
  intro i hi si
  have plus := (ParityGrowth.plus u t.B h s i).mpr ⟨hi,.inl si⟩
  change move ((frame u t.B h s).role i) (h i) δ + (τ+δ) = _
  rw [plus,move,←f.src i hi si]
  grind

variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]

omit [DecidableLE P] [Field F] [DecidableEq F] in
theorem finer {x : Lex P} (w : Whole sc x) : Whole (tiny sc) x := by
  obtain ⟨z,hz⟩ := w
  refine ⟨z*32,?_⟩
  unfold ParityPriceRead.Enc at *
  rw [hz,scaled sc,IntModule.mul_zsmul]

omit [DecidableLE P] [Field F] [DecidableEq F] in
theorem refineAll (a : Exact sc h τ) : Exact (tiny sc) h τ :=
  ⟨fun i => finer sc (a.values i),finer sc a.time⟩

omit [DecidableLE P] [Field F] [DecidableEq F] in
theorem halfFine (d : Whole sc (δ+δ)) : Whole (tiny sc) δ := by
  obtain ⟨k,hk⟩ := d
  refine ⟨k*16,?_⟩
  change (δ.aux+δ.aux)+(δ.aux+δ.aux) = k • sc.unitW at hk
  have m : k • sc.unitW = (k*16) • (tiny sc).unitW + (k*16) • (tiny sc).unitW := by
    rw [scaled sc,←IntModule.mul_zsmul,←IntModule.add_zsmul]
    congr 1
    omega
  rw [m] at hk
  change δ.aux+δ.aux = _
  grind

omit [DecidableLE P] [DecidableEq F] in
theorem elapsed (a : Exact sc h τ)
    (f : First (frame u t.B h s) (limit []) t.M (δ+δ)) : Whole (tiny sc) δ := by
  obtain ⟨i,j,_,eq,_⟩ := f.1.resolve_left (by simp [limit])
  have sum := combine sc (a.values i) (a.values j)
  apply halfFine
  rw [←eq]
  unfold deadline
  split
  · exact sum
  · exact combine sc sum sum

omit [LT P] [Std.LawfulOrderLT P] [DecidableLE P] in
theorem wholeIf (a : Exact sc h τ)
    (v : (∀ i j, t.M i j ≠ 0 → i ∈ t.B ∧ j ∈ t.N))
    (f : First (frame u t.B h s) (limit []) t.M (δ+δ))
    (none : ∀ i j, Strong (frame u t.B (moved u t h s δ) s) i j →
      ¬ (graph u t (moved u t h s δ) (τ+δ)).edge i j) : Whole sc δ := by
  obtain ⟨i,j,b,eq,nz⟩ := f.1.resolve_left (by simp [limit])
  have endEq := (converging_time b.2.2).2.mp eq
  unfold deadline at eq
  split at eq
  · rename_i collision
    obtain ⟨hi,hj⟩ := v _ _ nz
    exact False.elim (none i j ⟨b.1,collision⟩
      ((crossing u b.1).mpr ⟨.inl ⟨hi,hj,nz⟩,endEq⟩))
  · have e : δ = h i + h j := by
      change h i + h j + (h i + h j) = δ+δ at eq
      grind
    rw [e]
    exact combine sc (a.values i) (a.values j)

omit [Field F] [DecidableEq F] in
theorem normRead (a : Exact (tiny sc) h τ) (f : Form u sc t h τ)
    (k : Nat) (hk : k ∈ ids u) (hn : source t.B k = false) :
    ParityPriceRead.read (tiny sc) (h (2*k) + τ) +
      ParityPriceRead.read (tiny sc) (h (2*k+1) + τ) -
      ParityPriceRead.read (tiny sc) (τ+τ) =
    ParityRoute.code (digit k (2*sign t.B (2*k))) (ledger u) := by
  obtain ⟨z,hz⟩ := combine _ (a.values (2*k)) a.time
  obtain ⟨w,hw⟩ := combine _ (a.values (2*k+1)) a.time
  obtain ⟨b,hb⟩ := combine _ a.time a.time
  have p := ParityPriceRead.add _ (ParityPriceRead.add _ hz hw) (ParityPriceRead.neg _ hb)
  have eq := f.ordinary k hk hn
  rw [show h (2*k)+τ+(h (2*k+1)+τ) + -(τ+τ) =
    (base u sc t.B).h (2*k)+(base u sc t.B).h (2*k+1) by grind] at p
  have o := ParityPriceRead.add _ (origin u sc _ (scaled sc) t.B (2*k))
    (origin u sc _ (scaled sc) t.B (2*k+1))
  have same := (ParityPriceRead.decode _ p).symm.trans (ParityPriceRead.decode _ o)
  have q : ParityPriceDigits.sign t.B (2*k+1) = sign t.B (2*k) := by
    simp only [source,ParityDefect.single,ParityCode.pair,sign,ParityPriceDigits.sign] at hn ⊢
    by_cases x : 2*k ∈ t.B <;> by_cases y : 2*k+1 ∈ t.B <;> simp_all
  rw [ParityPriceRead.decode _ hz,ParityPriceRead.decode _ hw,ParityPriceRead.decode _ hb,
    position u k hk]
  rw [show 2*k/2=k by omega,show (2*k+1)/2=k by omega,q] at same
  rw [Int.mul_assoc]
  change z+w + -b = 32*(sign t.B (2*k)*32^k) + 32*(sign t.B (2*k)*32^k) at same
  omega

noncomputable def book (a : Exact (tiny sc) h τ) (f : Form u sc t h τ) :
    Chart u t.B h (graph u t h τ) where
  value x := ParityPriceRead.read (tiny sc) (x+τ)
  shift := ParityPriceRead.read (tiny sc) (τ+τ)
  confined := by
    rintro d ⟨k,hk,_,rfl⟩
    exact ⟨k,(ParityPriceMotion.enabled u t k hk).2,fun i hi => _root_.of_decide_eq_true hi⟩
  rev := by
    rintro i j ⟨edge,eq⟩
    refine ⟨Or.symm edge,?_⟩
    rw [ParityTight.sep_symm,AddCommMonoid.add_comm,eq]
  paired := by
    intro i j ne edge
    obtain ⟨_,x⟩ := combine _ (a.values i) a.time
    obtain ⟨_,y⟩ := combine _ (a.values j) a.time
    exact ParityPriceRead.shift _ x y ((crossing u ne).mp edge).2
  src := by
    intro i hi hs
    rw [f.src i hi hs,ParityPriceRead.decode _ (origin u sc _ (scaled sc) t.B i),position u _ hi]
    rfl
  norm := normRead u sc a f

#print axioms combine
#print axioms after
#print axioms beginExact
#print axioms beginForm
#print axioms carry
#print axioms finer
#print axioms refineAll
#print axioms halfFine
#print axioms elapsed
#print axioms wholeIf
#print axioms normRead
end ParityGrowthWave
