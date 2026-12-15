import WordBootPenalty
import WordBootProgram

/-! Connect the real padded field buffer and the bounded native weight
file to the first-event scan ABI. Abstract legacy tags are used only in
the spec instance, not stored in any native memory. -/
namespace WordBootPanel
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open PortController (grand Begin Loaded loc span totalColumns)
open ParityPriceDigits (count)
open WordBootWeightSpec (weightsOK mass line)

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {C : Codec F f} {u : Input F P} {sc : Scalars P} {x y : Ctrl F P} {σ : State b f} {H : File b}

structure Main (u : Input F P) (H : File b) (w : Nat→Int) : Prop where
  correct : ∀ j<count u, get H.main .digit j 0 0 = line u w j
  scale : atReg H.env .scale (-1)
  one : atReg H.env .outer 1

omit [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem rows {w : Nat→Int} (start : WordBootWeightRun.Ready σ H w u.g u.g)
    {T : File b} (f : WordBootPenalty.filled H.main T.main u.g (u.m/2)
      (2*(mass u w : Int)+1)) (scope : Small b (count u))
    (scale : atReg T.env .scale (-1)) (one : atReg T.env .outer 1) :
    Main u T w := by
  refine ⟨?_,scale,one⟩
  intro j hj
  rw [f j (scope.down (by omega)),line]
  by_cases real : j<u.g
  · rw [ite_eq_left real,ite_eq_right (by omega : ¬(u.g≤j ∧ j<u.g+u.m/2))]
    exact start.weights _ real
  · have p : u.g≤j ∧ j<u.g+u.m/2 := by unfold count at hj; omega
    rw [ite_eq_left p,ite_eq_right real]

omit [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem line_bound {w : Nat→Int} {W : Nat} (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (j : Nat) : (line u w j).natAbs ≤ 2*(u.g*W)+W+1 := by
  unfold line
  split
  · have h := bounded j (by assumption)
    omega
  · have e : WordBootWeightRun.sum w u.g=mass u w := rfl
    have r := WordBootWeightRun.sum_bound bounded u.g (Nat.le_refl _)
    rw [e] at r
    omega

omit [DecidableEq F] in
theorem assemble {w : Nat→Int} {W : Nat} (legacy : Begin sc u x)
    (load : Loaded sc u y) (field : σ.data=(lower b C y).data)
    (even : u.m%2=0) (words : Main u H w) (correct : weightsOK u sc w)
    (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (room : Small b (2*(2*(u.g*W)+W+1)))
    (mem : Small b (u.m*span u)) :
    WordBootRows.Panel C u x σ H := by
  constructor
  intro i hi
  constructor
  · intro c hc
    rw [field]
    change C.dec (C.enc (y.field (idx b (loc u i c)).val))=x.field (loc u i c)
    -- The input view also requires that this real address was not truncated
    -- by the finite word index. This is an independent structural bound.
    rw [C.ok]
    have inBounds : c<span u := by have e := totalColumns u even; unfold grand at e; omega
    have bound := Nat.mul_le_mul_right (span u) (show i+1≤u.m by omega)
    rw [Nat.succ_mul] at bound
    have ix : Small b (loc u i c) := mem.down (by unfold loc; omega)
    rw [idx_eq ix,load.data.done hi inBounds,legacy.mem.data.done hi inBounds]
  · intro j hj l hl
    rw [words.correct _ hj,words.correct _ hl]
    exact WordBootWeightSpec.exact_order correct legacy.prices hj hl
  · intro j hj l hl
    rw [words.correct _ hj,words.correct _ hl]
    unfold Fits Small at *
    have a := line_bound (u:=u) bounded j
    have z := line_bound (u:=u) bounded l
    omega
  · exact words.scale
  · exact words.one

#print axioms assemble
end WordBootPanel
