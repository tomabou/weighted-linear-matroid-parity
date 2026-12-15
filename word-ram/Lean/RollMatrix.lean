import RollRoute
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A single instruction list for the entire tensor matrix product.  The
emitted code depends on the scalar table, never on the exponent, input
dimensions, or field.  Its input/output convention is the explicit
mixed-digit layout of RollBlocks.  Both previous vectors, arbitrary
pre-existing data below the allocation pointer (except scalar scratch),
and all index registers above this routine's scratch bank are preserved.
-/
namespace RollMatrix
open Lean.Grind RollCode RollPower RollBlocks RollTensor RollRoute TensorBlocks
  ParityMachine ParityCode
attribute [local instance] Semiring.natCast Ring.intCast

def engine (t : Table) :=
  (both t ;;ₛ RollProduct.multiply (base t+2)) ;;ₛ power t.r (square t) (afterCode t)

def program (t : Table) (pc : Nat) := emit (engine t) pc

def engineCost (t : Table) (h : Nat) :=
  (bothCost t h + (t.r^h*6+5)) + (2+pay t.r (square t) (afterCode t) h 1)

def factor (t : Table) :=
  rate (area t) t.r (beforeCode t false) + rate (area t) t.r (beforeCode t true) +
    rate t.r (square t) (afterCode t) + 22

def price (t : Table) (h : Nat) :=
  factor t * (h+1) * (max t.r (square t))^h

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {t : Table}
  {h : Nat} {v : Pair F}

structure Output (t : Table) (h : Nat) (v : Pair F) (x y : Tape F) : Prop where
  start : x.ix 2 ≤ y.ix 0
  dim : y.ix 1 = y.ix 0 + (square t)^h
  space : y.ix 1 ≤ y.ix 2
  preserve : Preserve t x y
  result : ∀ i, i<(square t)^h → y.mem (y.ix 0+i) = image t h v i

theorem execute (ok : Valid t F) (s : RollRoute.Input t h v x) :
    ∃ y, Runs (engine t) x y (engineCost t h) ∧ Output t h v x y := by
  obtain ⟨z,bothRun,p,q⟩ := run_both ok s
  obtain ⟨w,had,hprod⟩ := RollProduct.product q.vectors
  have keep : Preserve t z w := ⟨by rw [hprod.write,hprod.stop];omega,
    fun i hi => hprod.high i hi,fun i _ lt => hprod.keep i lt⟩
  have lo : reserve t ≤ z.ix 2 := by
    have := s.leftLo
    have := s.leftEnd
    have := s.leftSpace
    have := p.alloc
    omega
  have start : RollPower.Start w t.r (afterCode t) h 1 (active t h v) := by
    refine ⟨by rw [hprod.start];exact Nat.le_trans (RollRoute.last t) lo,
      by rw [Nat.mul_one,hprod.start,hprod.stop],by rw [hprod.write];exact Nat.le_refl _,
      hprod.depth.trans q.saved,?_⟩
    rw [Nat.mul_one]
    exact hprod.value
  obtain ⟨y,out,r⟩ := RollPower.execute (rank_pos ok) (squarePos t) (RollBlocks.after_ok t ok) start
  have stable : Preserve t w y := ⟨r.bump,
    fun i hi => r.fixed _ (by have := (RollRoute.index t).2;omega),
    fun i l u => r.stable i (Nat.le_trans (RollRoute.last _) l) u⟩
  refine ⟨y,(bothRun.seq had).seq out,?_,?_,r.space,(p.trans keep).trans stable,?_⟩
  · exact Nat.le_trans p.alloc (Nat.le_trans (Nat.le_of_eq hprod.start.symm) r.monotone)
  · simpa using r.dim
  · intro i hi
    exact r.output i (by simpa using hi)

theorem estimate (t : Table) (h : Nat) (pos : 0 < t.r) : engineCost t h ≤ price t h := by
  let M := max t.r (square t)
  have area_le : area t ≤ square t := Nat.mul_le_mul_left t.d t.le
  have room : max (area t) t.r ≤ M := by unfold M;omega
  have power_le := Nat.pow_le_pow_left room h
  have one : 0 < (h+1)*M^h := Nat.mul_pos (by omega) (Nat.pow_pos (by unfold M;omega))
  have terms : t.r^h ≤ (h+1)*M^h :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_max_left _ _) _)
      (Nat.le_mul_of_pos_left _ (by omega))
  have step (s : Bool) :
      pay (area t) t.r (beforeCode t s) h 1 ≤
        rate (area t) t.r (beforeCode t s) * ((h+1)*M^h) := by
    have b := charged (areaPos t) pos (by decide : 0<1) (beforeCode t s) h
    rw [Nat.mul_one,Nat.mul_assoc] at b
    exact Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ power_le))
  have lastPay := charged pos (squarePos t) (by decide : 0<1) (afterCode t) h
  rw [Nat.mul_one,Nat.mul_assoc] at lastPay
  have left := step false
  have right := step true
  unfold engineCost bothCost amount price factor
  rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  unfold M at *
  omega

theorem multiply (ok : Valid t F) (s : RollRoute.Input t h v x)
    {p : Data F} (packed : Packed t h v p) :
    ∃ y, Runs (engine t) x y (price t h) ∧ Output t h v x y ∧
      ∀ z ∈ outputs t h, y.mem (y.ix 0+atOutput t h z) = product (t.b^h) p z := by
  obtain ⟨y,run,r⟩ := execute ok s
  exact ⟨y,run.mono (estimate t h (rank_pos ok)),r,
    fun z hz => (r.result _ (outputBound _ _ _)).trans (product_ok t ok h packed hz)⟩

theorem machine {P : Type} [IntModule P] [LE P] [DecidableLE P]
    (ok : Valid t F) (s : RollRoute.Input t h v x)
    (sc : Scalars P) (input : ParityCode.Input F P) (ctrl : Ctrl F P)
    (front back : Program) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ program t front.length ++ back) sc input)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (engine t))) j ∧
      j ≤ price t h ∧ Output t h v x y := by
  obtain ⟨y,e,r⟩ := execute ok s
  obtain ⟨j,seg,lim⟩ := RollCode.bounded sc input e ctrl front back
  exact ⟨y,j,seg,Nat.le_trans lim (estimate t h (rank_pos ok)),r⟩

#print axioms execute
#print axioms estimate
#print axioms multiply
#print axioms machine
end RollMatrix
