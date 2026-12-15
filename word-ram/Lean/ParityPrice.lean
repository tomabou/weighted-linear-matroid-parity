import ParityLoop

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The perturbation group for the uniform cost model.  Both coordinates
live in the *given* weight space.  No field structure, Archimedean
hypothesis, or integer cast to that space is required.
-/
namespace ParityPrice
open Lean.Grind ParityCode ParityPad ParityUnperturb ParityCollision ParityLoop

structure Lex (P : Type) where
  main : P
  aux : P
  deriving DecidableEq

variable {P F : Type}

theorem ext {a b : Lex P} (h : a.main = b.main) (k : a.aux = b.aux) : a = b := by
  cases a; cases b; simp_all

instance [IntModule P] : IntModule (Lex P) where
  zero := ⟨0,0⟩
  add a b := ⟨a.main+b.main,a.aux+b.aux⟩
  neg a := ⟨-a.main,-a.aux⟩
  sub a b := ⟨a.main-b.main,a.aux-b.aux⟩
  nsmul := ⟨fun n a => ⟨n • a.main,n • a.aux⟩⟩
  zsmul := ⟨fun n a => ⟨n • a.main,n • a.aux⟩⟩
  add_zero _ := ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ :=
    ext (IntModule.zsmul_natCast_eq_nsmul _ _) (IntModule.zsmul_natCast_eq_nsmul _ _)

instance [LE P] : LE (Lex P) where
  le a b := a.main ≤ b.main ∧ (b.main ≤ a.main → a.aux ≤ b.aux)
instance [LE P] : LT (Lex P) := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩
instance [LE P] : Std.LawfulOrderLT (Lex P) := ⟨fun _ _ => Iff.rfl⟩
instance [LE P] [DecidableLE P] : DecidableLE (Lex P) := fun a b =>
  inferInstanceAs (Decidable (a.main ≤ b.main ∧ (b.main ≤ a.main → a.aux ≤ b.aux)))

theorem compare [LE P] (a b : Lex P) :
    a ≤ b ↔ a.main ≤ b.main ∧ (b.main ≤ a.main → a.aux ≤ b.aux) := Iff.rfl

instance [LE P] [Std.IsLinearOrder P] : Std.IsLinearOrder (Lex P) where
  le_refl a := by rw [compare]; grind
  le_trans a b c := by rw [compare,compare,compare]; grind
  le_antisymm a b := by rw [compare,compare]; intros; apply ext <;> grind
  le_total a b := by rw [compare,compare]; grind

instance [IntModule P] [LE P] [Std.IsLinearOrder P] [OrderedAdd P] :
    OrderedAdd (Lex P) where
  add_le_left_iff {a b} c := by
    rw [compare,compare]
    change _ ↔ a.main + c.main ≤ b.main + c.main ∧
      (b.main + c.main ≤ a.main + c.main → a.aux + c.aux ≤ b.aux + c.aux)
    simp only [←OrderedAdd.add_le_left_iff]

def drop (P : Type) [IntModule P] [LE P] : Forget (Lex P) P where
  map := Lex.main
  zero := rfl
  add _ _ := rfl
  mono _ _ h := h.1

variable [IntModule P] [LE P] (u : Input F P) (sc : Scalars P)

def half (x : Lex P) : Lex P := ⟨sc.half x.main,sc.half x.aux⟩

theorem halves (x : Lex P) : half sc x + half sc x = x :=
  ext (sc.halves _) (sc.halves _)

def scalars : Scalars (Lex P) where
  unitW := ⟨sc.unitW,0⟩
  half := half sc
  positive h := sc.positive h.1
  halves := halves sc

def tag (i : Nat) := ((32 : Int)^i) • sc.unitW

variable [DecidableLE P]

def weight (e : Nat × Nat) : Lex P :=
  ⟨ParityPenalty.extend (extra u) u.w (penalty u sc) e, tag sc (e.1/2)⟩

theorem project (i : Nat × Nat) (_ : i ∈ lines u) :
    (drop P).map (weight u sc i) = ParityPenalty.extend (extra u) u.w (penalty u sc) i := rfl

variable [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] {S : Type}

theorem correct (init : ParityInit.Table Nat F → S) (read : S → List Nat)
    (tick : S → Option S) (I : S → Prop)
    (load : ∀ q, ParityInit.Valid (matrix u) u.rows (ParityBud.ends (lines u))
        (ParityDecode.cost (weight u sc) (half sc)) q →
      read (init q) = q.B ∧ (0 < ParityDefect.defect q.B (lines u) → I (init q)))
    (ctrl : Controller u sc (drop P) read tick I) :
    Solves u (solve u sc (weight u sc) (half sc) init read tick) :=
  ParityLoop.correct sc (drop P) _ _ (halves sc) (project u sc) init load ctrl

#print axioms ext
#print axioms compare
#print axioms halves
#print axioms project
#print axioms correct
end ParityPrice
