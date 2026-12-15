import ForestLedger

/-!
Input-level result for all genuine first merges, using the actual
masked pivot. The record deliberately separates tight-edge
feasibility, real-price conservation and closure from the omitted
recursive controller and operation-count theorem.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityTight ParityInvariantPrice ParityBridge
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z}

namespace Post
structure Physical (q : Post w) : Prop where
  bt1 : ∃ rows cols K, rows.length = cols.length ∧ rows.length ≤ 1 ∧
    Represents (ParityPad.matrix u) u.rows t.B t.N rows cols q.table K
  bt2 : q.BT2
  ledger : Ledger u sc (drop P) t.B t.N q.table q.signed
  df1 : ∀ e ∈ ParityCollision.lines u, (drop P).map (amount t.B q.signed e) = target u sc e
  df2 : ∀ x y, Touch q.table x y →
    sep q.zone (rate z) (keys u t) x y ≤ q.signed x + q.signed y
  df3 : q.parent ≠ none → q.signed (tip u) + q.signed (bud u) = 0 ∧
    sep q.zone (rate z) (keys u t) (tip u) (bud u) = 0
  dual : Nonempty (Dual q.graph (Touch q.table) (Option Nat) (Lex P))
  safe : ∀ R L, q.Reach R L → q.Safe R L
  final : q.Final q.result.1 q.result.2
  closed : q.Strict (fun x => x ∈ q.result.1) q.result.2

theorem physical (q : Post w) (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q) :
    q.Physical := by
  refine ⟨q.represents v,q.border v,q.edited v,q.df1 v,q.feasible v ok,?_,
    ⟨q.dual v ok⟩,fun _ _ => safe v,q.finish v,q.atStop v ok⟩
  intro np
  obtain ⟨r,pr⟩ := Option.ne_none_iff_exists'.mp np
  exact q.dummyDF pr
#print axioms physical

end Post

theorem firstPhysical (run : ParityEncounter.run u sc = .merge t z) :
    ∃ w : Certificate u sc t z, ∃ q : Post w, ∃ i j x y xs ys,
      Chosen w q i j x y xs ys ∧ q.Physical := by
  have h := ParityEncounter.progress u sc
  rw [run] at h
  obtain ⟨q,i,j,x,y,xs,ys,c⟩ := chosen h.1.1 h.1.2.2.2 h.2
  exact ⟨_,q,i,j,x,y,xs,ys,c,q.physical h.1.1 c.ready⟩
#print axioms firstPhysical

end ForestLine
