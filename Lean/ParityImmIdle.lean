import ParityImmReady

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
At an immediate merge there cannot simultaneously be a complementary
sender and a real idle endpoint. For the idle line, all forest digits
are zero, while its own unshifted endpoint digit is nonzero.
This proof does not require the support edge on the hypothetical
sender-idle contact.
-/
namespace ImmIdle
open Lean.Grind ParityCode ParityPrice ParityGuard ParityGrowth
  ParityGrowthSolve ParityGrowthWave ParityPricePlain
  ParityCollision ParityBud ParityRoute ParityUnits

variable {Q : Type} {g : Frame Nat Nat Q}

theorem absent (f : ParityForest.Forest g Nat) (k : Nat)
    (forbidden : ∀ i, g.role i = .plus → f.owner k ≠ g.block i)
    (n i : Nat) (si : g.role i = .plus) : ParityForest.read f n i k = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [ParityForest.read,if_neg (forbidden i si)]
    cases e : f.prev (g.block i) with
    | none => rfl
    | some j => exact ih j (f.parent i j si e).1

theorem single (B : List Nat) (x : Nat) : small (digit (x/2) (sign B x)) := by
  intro i
  unfold digit sign
  grind

variable {P F : Type} (u : Input F P)
  [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Field F] [DecidableEq F]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  (sc : Scalars P) {t : ParityInit.Table Nat F} {z : Result P} {r gate a : Nat}
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
  (out : ParityGrowthSolve.run u sc t = some z) (b : ImmReady.Ready u t z r gate a)

include w in
theorem label (x : Nat) (liveX : x ∈ ends (lines u))
    (flat : z.h x = (ParityGrowthEvent.base u sc t.B).h x)
    {time : Int} (elapsed : ParityPriceRead.Enc (ParityPriceOffset.tiny sc) z.time time) :
    (book u sc w.whole w.form).value (z.h x) =
    code (digit (x/2) (sign t.B x)) (ledger u) + time := by
  have value := ParityPriceOffset.origin u sc _ (ParityPriceOffset.scaled sc) t.B x
  change ParityPriceRead.read _ (z.h x + z.time) = _
  rw [flat,ParityPriceRead.decode _ (ParityPriceRead.add _ value elapsed),
    ParityGrowthEvent.position u _ ((live_iff u _).mp liveX)]
  rfl

include w out b in
theorem no_tie (i j : Nat)
    (si : (frame u t.B z.h z.forest).role i = .plus)
    (sj : (frame u t.B z.h z.forest).role j = .idle) (nj : j ∈ ends (lines u))
    (e : z.h i + z.h j = 0) : False := by
  let c := book u sc w.whole w.form
  let f := forest (units c w.law)
  let p := ParityForest.paths f
  have absentJ (l : Nat) (sl : (frame u t.B z.h z.forest).role l = .plus) :
      j/2 ≠ l/2 := Ne.symm (ParityGrowthRun.otherLine
        (u:=u) (B:=t.B) (h:=z.h) (s:=z.forest) (i:=i) (j:=j)
        ⟨si,sj,(live_iff u j).mp nj⟩ sl)
  have empty (x : Nat) (sx : (frame u t.B z.h z.forest).role x = .plus) :
      p.coeff x (j/2) = 0 := absent f _ absentJ _ x sx
  have flatJ := ParityGrowthTilt.drive u sc (ParityGrowthTilt.start u sc t) _ (τ:=0) out j
  rw [sj,ParityGrowthTilt.pos] at flatJ
  have flatA := (ImmData.original u sc w b.data).2
  obtain ⟨time,elapsed⟩ := w.whole.time
  have r₁ := label u sc w a b.data.memA flatA elapsed
  have r₂ := label u sc w j nj flatJ elapsed
  have ae : r/2 ≠ a/2 := fun x => b.data.different (x.trans b.data.together.symm)
  have l₁ : c.value (z.h r) + c.value (z.h a) = c.shift := c.paired _ _ ae b.data.links.2
  have l₂ : c.value (z.h i) + c.value (z.h j) = c.shift := by
    apply (ParityPriceScan.key_sum u sc w.whole w.form i j).mpr
    exact congrArg Lex.aux e
  have l₃ : code (p.coeff i) (ledger u) = c.value (z.h i) := p.price i si
  have l₄ : code (p.coeff r) (ledger u) = c.value (z.h r) := p.price r b.data.sr
  change c.value (z.h a) = _ at r₁
  change c.value (z.h j) = _ at r₂
  have eq : code (p.coeff i) (ledger u) - code (p.coeff r) (ledger u) =
      code (digit (a/2) (sign t.B a)) (ledger u) -
      code (digit (j/2) (sign t.B j)) (ledger u) := by omega
  have m : j/2 ∈ ledger u := List.mem_cons_of_mem _ ((live_iff u j).mp nj)
  have diff := recover (p.bounded i si) (p.bounded r b.data.sr)
    (single t.B a) (single t.B j) (ledger u) eq (j/2) m
  rw [empty i si,empty r b.data.sr,digit,digit,if_neg (absentJ a b.data.sa),if_pos rfl] at diff
  unfold sign at diff
  split at diff <;> omega

include w out b in
theorem no_edge (i j : Nat)
    (si : (frame u t.B z.h z.forest).role i = .plus)
    (sj : (frame u t.B z.h z.forest).role j = .idle) (nj : j ∈ ends (lines u))
    (e : (graph u t z.h z.time).edge i j) : False := by
  have off := ParityGrowthRun.otherLine
    (u:=u) (B:=t.B) (h:=z.h) (s:=z.forest) (i:=i) (j:=j)
    ⟨si,sj,(live_iff u j).mp nj⟩ si
  exact no_tie u sc w out b i j si sj nj ((crossing u off).mp e).2


include v w out b in
theorem closed (i j : Nat)
    (si : (frame u t.B z.h z.forest).role i = .plus)
    (sj : (frame u t.B z.h z.forest).role j = .idle)
    (e : (graph u t z.h z.time).edge i j) : False := by
  refine no_edge u sc w out b i j si sj ?_ e
  apply v.part.symm.subset
  rcases e.1 with ⟨_,m,_⟩|⟨m,_,_⟩
  · exact List.mem_append_right _ m
  · exact List.mem_append_left _ m

#print axioms absent
#print axioms single
#print axioms label
#print axioms no_tie
#print axioms no_edge
#print axioms closed
end ImmIdle
