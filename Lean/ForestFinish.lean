import ForestSafe

/-!
A dense, executable re-scan on a supplied matrix, price vector,
starting sender list and idle line list. The preceding extraction
of the merged state is mathematical, not a compiled RAM program.
The dense scan makes no claimed running-time contribution to the
paper's target. The exact safety properties hold for *any* permitted
ordering, not just for the deterministic choice made by sweep.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestTransport ForestErasure
variable {F P : Type} {u : Input F P}

def pairs (R L : List Nat) :=
  R.flatMap (fun x => L.flatMap (fun k => [(x,2*k),(x,2*k+1)]))

theorem enumerated {x g : Nat} {R L : List Nat} :
    (x,g) ∈ pairs R L ↔ x ∈ R ∧ g/2 ∈ L := by
  simp only [pairs,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,k,hk,⟨rfl,b⟩|⟨rfl,b⟩⟩ <;> exact ⟨ha,by rwa [show g/2 = k by omega]⟩
  rintro ⟨hx,hg⟩
  exact ⟨x,hx,g/2,hg,by omega⟩

variable [IntModule P] [DecidableEq P] [Field F] [DecidableEq F]

def test (M : Nat → Nat → F) (B : List Nat) (h : Nat → Lex P) (e : Nat × Nat) : Bool :=
  let x := e.1
  let g := e.2
  decide (((x ∈ B ∧ g ∉ B ∧ M x g ≠ 0) ∨ (g ∈ B ∧ x ∉ B ∧ M g x ≠ 0)) ∧
    h x + h g = 0)

def sweep (M : Nat → Nat → F) (B : List Nat) (h : Nat → Lex P) :
    Nat → List Nat → List Nat → List Nat × List Nat
  | 0, R, L => (R,L)
  | n+1, R, L =>
    match (pairs R L).find? (test M B h) with
    | none => (R,L)
    | some (_,g) => sweep M B h n (mate g :: R) (L.erase (g/2))

variable [LE P] [DecidableLE P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z}

#print axioms enumerated

namespace Post
variable (q : Post w)

theorem observed {x g : Nat} :
    test q.table t.B z.h (x,g) = true ↔ q.tightEdge x g := by
  simp [test,tightEdge,edge,adjacent]

def Final (R L : List Nat) :=
  let S := fun x => x ∈ R
  q.Reach S L ∧ R.Nodup ∧ q.Closed S L

theorem complete (v : ParityPriceEvent.Valid u sc t) (n : Nat) (R L : List Nat)
    (run : q.Reach (fun x => x ∈ R) L) (nd : R.Nodup) (fuel : L.length ≤ n) :
    let z' := sweep q.table t.B z.h n R L
    q.Final z'.1 z'.2 := by
  induction n generalizing R L with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero (show L.length = 0 by omega)
    subst L
    exact ⟨run,nd,safe v run,fun _ _ _ h => (List.not_mem_nil h).elim⟩
  | succ n ih =>
    rw [sweep]
    cases f : (pairs R L).find? (test q.table t.B z.h) with
    | none =>
      refine ⟨run,nd,safe v run,?_⟩
      intro x g sx hg
      exact fun hit => List.find?_eq_none.mp f (x,g) (enumerated.mpr ⟨sx,hg⟩)
        (q.observed.mpr hit)
    | some e =>
      obtain ⟨x,g⟩ := e
      obtain ⟨sx,hg⟩ := enumerated.mp (List.mem_of_find?_eq_some f)
      have link := q.observed.mp (List.find?_some f)
      have next := Reach.add run sx hg link
      have step : q.Reach (fun y => y ∈ mate g :: R) (L.erase (g/2)) := by
        rw [show (fun y => y ∈ mate g :: R) = (fun y => y ∈ R ∨ y = mate g) from
          funext (fun y => by simp [or_comm])]
        exact next
      have fresh : mate g ∉ R := by
        intro mem
        exact (active run _ mem).2 ((partner g).1.symm ▸ hg)
      exact ih _ _ step (List.nodup_cons.mpr ⟨fresh,nd⟩) (by
        rw [List.length_erase_of_mem hg]; omega)

open Classical in
noncomputable def roster :=
  (List.range (2*(u.g+u.m/2))).filter (fun x => decide (q.initial x))

theorem rosterSpec (x : Nat) : x ∈ q.roster ↔ q.initial x := by
  classical
  rw [roster,List.mem_filter,decide_eq_true_eq,List.mem_range]
  refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
  have a := (active (Reach.start (q:=q)) x hx).1
  have e : x/2 < u.g+u.m/2 := List.mem_range.mp a
  omega

noncomputable def result :=
  sweep q.table t.B z.h (idle u t z).length q.roster (idle u t z)

theorem finish (v : ParityPriceEvent.Valid u sc t) :
    q.Final q.result.1 q.result.2 := by
  have run : q.Reach (fun x => x ∈ q.roster) (idle u t z) := by
    rw [show (fun x => x ∈ q.roster) = q.initial from funext (fun x => propext (q.rosterSpec x))]
    exact .start
  exact q.complete v _ _ _ run (List.Nodup.sublist List.filter_sublist List.nodup_range)
    (Nat.le_refl _)
#print axioms observed
#print axioms complete
#print axioms rosterSpec
#print axioms finish

end Post

/-- Arbitrary original input; no assumptions on field characteristic,
matrix rank, dimension, or presence/length of the two arms. -/
theorem firstRescan (run : ParityEncounter.run u sc = .merge t z) :
    ∃ cert : Certificate u sc t z, ∃ q : Post cert,
      (∃ rows cols K, rows.length = cols.length ∧ rows.length ≤ 1 ∧
        ParityBridge.Represents (ParityPad.matrix u) u.rows t.B t.N rows cols q.table K) ∧
      (∀ S L, q.Reach S L → q.Safe S L) ∧ q.Final q.result.1 q.result.2 := by
  have h := ParityEncounter.progress u sc
  rw [run] at h
  obtain ⟨cert,⟨q⟩⟩ := fromInput run
  exact ⟨cert,q,q.represents h.1.1,fun _ _ => Post.safe h.1.1,q.finish h.1.1⟩
#print axioms firstRescan

end ForestLine
