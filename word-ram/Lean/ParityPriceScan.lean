import ParityPriceClosed
import ParityGrowthWave

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Remove the noncomputable integer observer from every operational search test.
Only the P-valued auxiliary register and the ordinary field and dual tests are used. -/
namespace ParityPriceScan
open Lean.Grind ParityCode ParityPrice ParityGuard ParityGrowth ParityGrowthRun
  ParityPricePlain ParityPriceOffset ParityGrowthWave ParitySenderScan
  ParityPriceMotion ParityBud

variable {F P : Type} (u : Input F P) [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Field F] [DecidableEq F] (sc : Scalars P) (t : ParityInit.Table Nat F)
  (h : Nat → Lex P) (τ : Lex P) (s : State)

def seek (i : Nat) := (pts u).find? (fun j => decide
  ((frame u t.B h s).role j = .plus ∧ (h i).aux + (h j).aux = 0))

def outgoing (i : Nat) : Option (Nat × Nat) := do
  if (frame u t.B h s).role i ≠ .plus then return ← none
  let j ← seek u t h s i
  if i/2 = j/2 then return ← none
  return (i,j)

def incoming (j : Nat) : Option (Nat × Nat) := do
  if (frame u t.B h s).role j ≠ .idle then return ← none
  let i ← seek u t h s j
  return (i,j)

def testEdge (e : Nat × Nat) :=
  decide (sep S (fun _ => τ) (cuts u t) e.1 e.2 =
    physical u t h τ e.1 + physical u t h τ e.2) &&
      readOne t.M t.B t.N e.1 e.2

def meet := ((pts u).filterMap (outgoing u t h s)).find? (testEdge u t h τ)
def discover := ((pts u).filterMap (incoming u t h s)).find? (testEdge u t h τ)

def grow : Nat → State → State
  | 0, z => z
  | n+1, z =>
    match meet u t h τ z with
    | some _ => z
    | none =>
      match discover u t h τ z with
      | none => z
      | some (i,j) => grow n (install z i j)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] {t h τ s}
  (a : Exact (tiny sc) h τ) (f : Form u sc t h τ)
  (law : Law u t.B h (graph u t h τ) s) (nn : 0 ≤ τ) (df : DF u t h τ)

omit [DecidableEq P] in
theorem key_sum (i j : Nat) :
    (book u sc a f).value (h i) + (book u sc a f).value (h j) = (book u sc a f).shift ↔
      (h i).aux+(h j).aux = 0 := by
  obtain ⟨x,hx⟩ := combine _ (a.values i) a.time
  obtain ⟨y,hy⟩ := combine _ (a.values j) a.time
  obtain ⟨z,hz⟩ := combine _ a.time a.time
  change ParityPriceRead.read _ (h i+τ) + ParityPriceRead.read _ (h j+τ) =
    ParityPriceRead.read _ (τ+τ) ↔ _
  rw [ParityPriceRead.decode _ hx,ParityPriceRead.decode _ hy,ParityPriceRead.decode _ hz]
  let w := (tiny sc).unitW
  change ((h i).aux+τ.aux)+((h i).aux+τ.aux) = x • w at hx
  change ((h j).aux+τ.aux)+((h j).aux+τ.aux) = y • w at hy
  change (τ.aux+τ.aux)+(τ.aux+τ.aux) = z • w at hz
  have iff : x+y=z ↔ (x+y) • w = z • w :=
    ⟨fun e => by rw [e],ParityPriceDigits.inject (tiny sc) _ _⟩
  rw [iff,IntModule.add_zsmul,←hx,←hy,←hz]
  grind

theorem outgoing_eq (i : Nat) :
    outgoing u t h s i = slot (atlas (book u sc a f) law) (pts u) i := by
  let c := book u sc a f
  have eq : seek u t h s i =
      (pts u).find? (wanted (units c law) (c.shift-c.value (h i))) := by
    unfold seek
    congr 1
    funext j
    simp only [wanted,key]
    change decide (_ ∧ _) = decide (_ ∧ c.value (h j) = c.shift-c.value (h i))
    have q : c.value (h i)+c.value (h j)=c.shift ↔ _ := key_sum u sc a f i j
    apply decide_eq_decide.mpr
    rw [←q]
    apply and_congr_right
    intro _
    omega
  rw [outgoing,eq]
  rfl

theorem incoming_eq (j : Nat) :
    incoming u t h s j = invite (book u sc a f) s j := by
  let c := book u sc a f
  have eq : seek u t h s j = (pts u).find? (fun i => decide
      ((frame u t.B h s).role i = .plus ∧ c.value (h i)+c.value (h j) = c.shift)) := by
    unfold seek
    congr 1
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [AddCommMonoid.add_comm]
    exact and_congr_right (fun _ => (key_sum u sc a f i j).symm)
  rw [incoming,eq]
  rfl

theorem meeting :
    meet u t h τ s = find (atlas (book u sc a f) law) (dual u nn df) (pts u) := by
  unfold meet
  rw [funext (outgoing_eq u sc a f law)]
  rfl

theorem discovery :
    discover u t h τ s = (waiting (book u sc a f) s).find? (check (dual u nn df)) := by
  unfold discover
  rw [funext (incoming_eq u sc (s:=s) a f)]
  rfl

theorem agrees (off : ∀ i ∈ t.B, i ∉ t.N) (n : Nat) :
    grow u t h τ n s = ParityGrowthRun.grow (dual u nn df) (book u sc a f) off n s law := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [grow,meeting u sc a f law nn df,discovery u sc a f nn df,ParityGrowthRun.grow]
    cases fnd : find (atlas (book u sc a f) law) (dual u nn df) (pts u) with
    | some => rfl
    | none =>
      split <;> first | rfl | contradiction | (split <;> first | rfl | contradiction | grind)

#print axioms key_sum
#print axioms outgoing_eq
#print axioms incoming_eq
#print axioms meeting
#print axioms discovery
#print axioms agrees
end ParityPriceScan
