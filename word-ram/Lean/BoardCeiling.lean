import BoardPriceWinner
import BoardAdjust
/-!
# One-sided hidden ledger invariant

Every physical height is an upper bound for its true dual, including
permanently hidden forward coordinates. Visible heights coincide by
Escrow. A hidden minus always moves at the largest possible velocity.
Hence a release may refresh ALL heights at once without increasing a
single key. This is the monotonicity actually used by the tariff.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar
open ParityProgressWitness (height)
open ParityShieldPort (depth)
open ForestLine.Executable.Desk (Response)
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j k d x y r t b : Nat} {c : Cutout}
  {sc : Scalars P} {δ : Lex P}

def Ceiling (a : Desk F P) (w : Books P) : Prop :=
  ∀ i ∈ a.shelf.axes, height w.sets w.cs w.p w.q i ≤ a.s.g.h i

namespace Ceiling
variable [Std.IsLinearOrder P] [OrderedAdd P]
  (v : Ceiling a w) (n : Network u a mark w)
include v n
open Pulse

theorem ticked (z : Ports a mark w) (bk : a.s.Catalogue sc) (nn : 0≤δ) :
    Ceiling (a.bump δ) (w.tick a mark δ) := by
  intro i mi
  let out := w.tick a mark δ
  have low : height w.sets w.cs w.p w.q i ≤ a.s.g.h i := v _ mi
  change height out.sets out.cs out.p out.q i ≤ move (a.s.g.role i) (a.s.g.h i) δ
  by_cases op : a.s.candidate i=true ∨ a.s.g.role i=.idle
  · rw [show height out.sets out.cs out.p out.q i = _ from z.movedHeight n mi op δ]
    cases a.s.g.role i <;> simp only [move] <;> grind
  have dark : a.s.g.role i=.minus := by
    cases h : a.s.g.role i with
    | plus => exact False.elim (op (.inl (bk.candidate h)))
    | idle => exact False.elim (op (.inr h))
    | minus => rfl
  change w.p i + velocity a mark δ i - depth w.sets out.q w.cs i ≤ _
  change w.p i-depth w.sets w.q w.cs i ≤ _ at low
  rw [amount_depth,dark,move]
  rw [amount_depth] at low
  cases key : mark (a.s.g.block i) with
  | none =>
    have eq : ∀ r∈w.cs,w.sets r i=true → out.q r=w.q r :=
      fun _ m on=>False.elim (Bool.false_ne_true ((z.unmarked n key m).symm.trans on))
    rw [amount_eq eq]
    simp only [velocity,key,dark,move]
    grind
  | some d =>
    obtain ⟨l,m,mask,changeQ,static⟩ := z.owner n key δ
    have rest : ∀ r∈w.cs,r≠l→w.sets r i=true→out.q r=w.q r :=
      fun _ mr ne on=>static _ mr ne (n.atKey mr on)
    rw [amount_one n.unique m rest changeQ]
    have yes := mask i mi
    by_cases e : i=d
    · subst d
      have no : w.sets l i=false := Bool.eq_false_iff.mpr (fun on=>((yes.mp on).2 rfl))
      simp only [velocity,key,no,Bool.false_eq_true,↓reduceIte,dark,move]
      grind
    have on := yes.mpr ⟨rfl,e⟩
    simp only [velocity,key,ite_eq_right e,on,↓reduceIte]
    cases a.s.g.role d <;> simp only [move] <;> grind

variable [Field F]
omit [OrderedAdd P] in
theorem folded (fr : a.shelf.Fresh (a.tag c t b)) (stem : a.s.before c=some r) :
    Ceiling (a.clip c t b) (w.folder a c t b) := by
  intro i mi
  have free : Desk.spare w.cs ∉ w.cs := fun e => Nat.lt_irrefl _ (Desk.spareGt e)
  unfold Books.folder
  rw [stem]
  change height (widen w.sets (Desk.spare w.cs) (area a c t)) (Desk.spare w.cs :: w.cs) (posted w a c t b) (credit w.q (Desk.spare w.cs)) i ≤ _
  rw [(newMetrics (q:=w.q) (p:=posted w a c t b) (S:=w.sets) free (area a c t) i i).2]
  by_cases axis : i∈a.shelf.axes
  · have p := v i axis
    change _ ≤ (a.s.fold c t b).g.h i
    rw [(Book.oldAxis fr axis).1,ParityProgressWitness.height,posted,oldPrice fr axis]
    exact p
  rw [vacantPrice n.loc.scope axis]
  change install w.p a.s.g.h (a.tag c t b) i ≤ (a.s.fold c t b).g.h i
  have eq : install w.p a.s.g.h (a.tag c t b) i = (a.s.fold c t b).g.h i := by
    rcases ((Shelf.axisRead (s:=a.shelf) (d:=a.tag c t b)).mp mi).resolve_left axis with ⟨_,e⟩
    change i=t ∨ i=b at e
    rcases e with rfl|rfl <;>
      simp only [Book.fold,install,Desk.tag,Cutout.clip,Book.mouth,↓reduceIte]
  rw [eq];exact Std.le_refl _

#print axioms ticked
#print axioms folded
end Ceiling
end PortChart.Exit
