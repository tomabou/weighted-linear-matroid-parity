import ParityGrowthPhase
import ParityPriceScan

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An executable run from the actual greedy panel until the first
sender collision. There is no failure branch on a valid nonterminal
input. A same-tree collision is a request to merge, not an augmentation.
-/
namespace ParityGrowthSolve
open Lean.Grind ParityCode ParityPrice ParityGuard ParityGrowth ParityGrowthRun
  ParityPricePlain ParityCollision ParityBud ParityPriceOffset ParityProgressNext
  ParityGrowthWave ParitySenderScan ParitySenderTrack ParityGrowthPhase

structure Result (P : Type) where
  h : Nat → Lex P
  time : Lex P
  forest : State
  x : Nat
  y : Nat

variable {F P : Type} (u : Input F P) [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  (sc : Scalars P) (t : ParityInit.Table Nat F)

def drive : Nat → (Nat → Lex P) → Lex P → State → Option (Result P)
  | 0, _, _, _ => none
  | n+1, h, τ, s =>
    match ParityPriceClosed.step u sc t h s with
    | none => none
    | some δ =>
      let z := moved u t h s δ
      let r := ParityPriceScan.grow u t z (τ+δ) (ids u).length s
      match ParityPriceScan.meet u t z (τ+δ) r with
      | none => drive n z (τ+δ) r
      | some (x,y) => some ⟨z,τ+δ,r,x,y⟩

def run := drive u sc t ((ids u).length+1) (ParityGrowthEvent.base u sc t.B).h 0 ParityGrowth.start

variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {t} {τ : Lex P} {h : Nat → Lex P} {s : State}

structure Certificate (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (z : Result P) : Prop where
  pos : 0 < z.time
  nn : 0 ≤ z.time
  df : DF u t z.h z.time
  law : Law u t.B z.h (graph u t z.h z.time) z.forest
  form : Form u sc t z.h z.time
  whole : Exact (tiny sc) z.h z.time
  ledger : ParityInvariantPrice.Ledger u sc (drop P) t.B t.N t.M (physical u t z.h z.time)
  hit : ParityPriceScan.meet u t z.h z.time z.forest = some (z.x,z.y)

theorem loop (even : u.m % 2 = 0) (pos : 0 < ParityDefect.defect t.B (lines u))
    (v : ParityPriceEvent.Valid u sc t) (w : Stable u sc t h τ s)
    (n : Nat) (room : (vacant u s).length < n) :
    ∃ z, drive u sc t n h τ s = some z ∧ Certificate u sc t z := by
  induction n generalizing s h τ with
  | zero => omega
  | succ n ih =>
    obtain ⟨δ,hd,first,df,law,openNow⟩ :=
      ParityPricePlain.advance u sc even pos v w.nn w.df w.law w.cls
    let z := moved u t h s δ
    let r := ParityPriceScan.grow u t z (τ+δ) (ids u).length s
    have nn : 0 ≤ τ+δ := by have := w.nn; grind
    have nz : 0 < τ+δ := by have := w.nn; grind
    have form := carry u sc w.form w.law δ
    have whole : Exact (tiny sc) z (τ+δ) :=
      ParityGrowthWave.after u _ (refineAll sc w.whole) (elapsed u sc w.whole first)
    have record := ParityPriceClosed.ledger u sc w.law w.ledger w.nn hd df
    have off : ∀ i ∈ t.B, i ∉ t.N :=
      fun _ hi hj => (List.nodup_append.mp (v.part.nodup_iff.mp (ParityPad.nd u))).2.2 _ hi _ hj rfl
    let d := dual u nn df
    let c := book u sc whole form
    have tr : Trace d c s r := by
      unfold r
      rw [ParityPriceScan.agrees u sc whole form law nn df off]
      exact total c law d off _ (List.length_filter_le _ _)
    obtain ⟨b,_⟩ := stop c d tr
    rw [drive,ParityPriceClosed.scanned u sc v first]
    change ∃ result, (match ParityPriceScan.meet u t z (τ+δ) r with
        | none => drive u sc t n z (τ+δ) r
        | some (x,y) => some ⟨z,τ+δ,r,x,y⟩) = some result ∧ _
    cases m : ParityPriceScan.meet u t z (τ+δ) r with
    | some xy =>
      obtain ⟨x,y⟩ := xy
      exact ⟨_,rfl,nz,nn,df,b,form,whole,record,m⟩
    | none =>
      rw [ParityPriceScan.meeting u sc whole form b nn df] at m
      have listed (i j) (nz : t.M i j ≠ 0) : i ∈ ends (lines u) ∧ j ∈ ends (lines u) := by
        obtain ⟨hi,hj⟩ := v.panel i j nz
        exact ⟨v.part.symm.subset (List.mem_append_left _ hi),
          v.part.symm.subset (List.mem_append_right _ hj)⟩
      have tight (i j) (ne : i/2 ≠ j/2) (nz : t.M i j ≠ 0) (eq : z i + z j = 0) :
          (graph u t z (τ+δ)).edge i j :=
        (crossing u ne).mpr ⟨.inl ⟨(v.panel i j nz).1,(v.panel i j nz).2,nz⟩,eq⟩
      obtain ⟨cls,lt,no⟩ := ParityGrowthPhase.change c off tr listed tight openNow m
      have next : Stable u sc t z (τ+δ) r :=
        ⟨nn,df,b,cls,form,ParityGrowthWave.after u sc w.whole
          (wholeIf u sc w.whole v.panel first no),record⟩
      exact ih next (by omega)

theorem complete (even : u.m % 2 = 0) (pos : 0 < ParityDefect.defect t.B (lines u))
    (v : ParityPriceEvent.Valid u sc t) :
    ∃ z, run u sc t = some z ∧ Certificate u sc t z :=
  loop u sc even pos v (opening u sc v) _ (Nat.lt_succ_of_le (List.length_filter_le _ _))

#print axioms loop
#print axioms complete
end ParityGrowthSolve
