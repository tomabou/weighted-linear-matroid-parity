import StencilPivotOutput
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The physical rank-vector producer. Registers 22 and 23 are the *only*
pivot arguments. The prefix reads the pivot from the current store; its
value must be tested by the caller before entering the inverse suffix.
The suffix emits the rank tag, not just an existential pair of vectors.
-/
namespace StencilPivotBuild
open Lean.Grind StencilCode StencilPort StencilRelink StencilShearScalar
  StencilPivotFrame StencilPivotOutput
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store eval)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y : Tape F} {N w D : Nat}

def probe (t : Table) := readCell t false 22
def finish (t : Table) := (save ;;ₜ StencilPivotPair.cmd t) ;;ₜ StencilPivotOutput.cmd
def cmd (t : Table) := probe t ;;ₜ finish t

def firstFee (t : Table) (w : Nat) := 2+StencilRawRead.cost t w
def secondFee (t : Table) (N w : Nat) :=
  (3+StencilPivotPair.fee t N w)+StencilPivotOutput.fee N
def price (t : Table) := 1200+5*(header t+8)
def factor (t : Table) := 3*price t

theorem chargedRead (t : Table) (pos : 0<w) :
    StencilRawRead.cost t w + 30 ≤ price t*w := by
  have extra := Nat.le_mul_of_pos_right (5*(header t+8)) pos
  unfold StencilRawRead.cost StencilRead.cost price
  rw [Nat.add_mul]
  omega

theorem charged (t : Table) (hn : 0<N) (hw : 0<w) :
    firstFee t w+1+secondFee t N w ≤ factor t*(N*w) := by
  have bound := chargedRead t hw
  have high := Nat.mul_le_mul_left N bound
  have count := Nat.le_mul_of_pos_left (StencilRawRead.cost t w) hn
  rw [factor,Nat.mul_assoc 3,Nat.mul_left_comm (price t) N]
  unfold firstFee secondFee StencilPivotPair.fee StencilPivotPass.fee StencilPivotLane.fee
    StencilPivotLane.bodyFee StencilPivotOutput.fee
  simp only [Nat.mul_add, Nat.mul_comm N 2, Nat.mul_comm N 3,Nat.mul_comm N 30] at high ⊢
  omega

theorem lookup (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N) :
    ∃ y, Runs (probe t) x y (firstFee t w) ∧
      Preserve x y ∧ y.mem 1=eval s (x.ix 22) (x.ix 23) := by
  obtain ⟨y,e,h,val,_⟩ := StencilShearScalar.read false b room (by decide : 22≤22)
    rfl rfl hd hr
  exact ⟨y,e,h,val⟩

theorem build (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N)
    (pivot : x.mem 1=eval s (x.ix 22) (x.ix 23)) (nz : x.mem 1≠0) :
    ∃ y, Runs (finish t) x y (secondFee t N w) ∧
      Output t s N w D (x.ix 22) (x.ix 23) x y := by
  obtain ⟨z,e,k,v⟩ := saveInv nz (lowFront b)
  have p := k.live b
  have d := k.fixed 22 (by unfold Saved;decide)
  have r := k.fixed 23 (by unfold Saved;decide)
  have inv : z.mem (z.ix 2)=(eval s (z.ix 22) (z.ix 23))⁻¹ := by
    rw [k.fixed 2 (by unfold Saved;decide),v,pivot,d,r]
  obtain ⟨u,g,f⟩ := StencilPivotPair.run p room (by omega) (by omega) inv
  obtain ⟨y,a,q⟩ := StencilPivotOutput.run p f
  rw [d,r] at q
  exact ⟨y,(e.seq g).seq a,Output.prepend (k.frame b) q⟩

theorem next (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N)
    (e : Preserve x y) (val : y.mem 1=eval s (x.ix 22) (x.ix 23))
    (nz : y.mem 1≠0) :
    ∃ z, Runs (finish t) y z (secondFee t N w) ∧
      Output t s N w D (x.ix 22) (x.ix 23) x z := by
  have d := e.fixed 22 (by unfold Saved;decide)
  have r := e.fixed 23 (by unfold Saved;decide)
  obtain ⟨z,g,h⟩ := build (e.live b) room (by omega) (by omega) (by rw [d,r];exact val) nz
  rw [d,r] at h
  exact ⟨z,g,Output.prepend (e.frame b) h⟩

theorem run (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N)
    (nz : eval s (x.ix 22) (x.ix 23)≠0) :
    ∃ y, Runs (cmd t) x y (factor t*(N*w)) ∧
      Output t s N w D (x.ix 22) (x.ix 23) x y := by
  obtain ⟨z,e,q,h⟩ := lookup b room hd hr
  obtain ⟨y,f,g⟩ := next b room hd hr q h (by rw [h];exact nz)
  have bound := charged t (Nat.lt_of_lt_of_le b.live.positive b.live.narrow) b.live.positive
  exact ⟨y,(e.seq f).mono (by omega),g⟩

#print axioms chargedRead
#print axioms charged
#print axioms lookup
#print axioms build
#print axioms run
end StencilPivotBuild
