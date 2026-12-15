import ParityPricePlain

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! An executable dense scan and the chronological price record for
every empty search before a nonsingleton unit is formed. -/
namespace ParityPriceClosed
open Lean.Grind ParityCode ParityPrice ParityPad ParityCollision
  ParityDefect ParityGuard ParityDecode ParityBud ParityProgressNext
  ParityProgressSlope ParityShieldPort ParityProgressWitness ParityPriceMotion
  ParityPriceEvent ParityGrowth ParityPricePlain ParityEnumerate ParityProgressEdit

variable {F P : Type} (u : Input F P) [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] (sc : Scalars P) {t : ParityInit.Table Nat F}
  {τ δ : Lex P} {h : Nat → Lex P} {s : State}

def usable (t : ParityInit.Table Nat F) (h : Nat → Lex P) (s : State) (e : Nat × Nat) : Bool :=
  let g := frame u t.B h s
  decide (g.block e.1 ≠ g.block e.2 ∧ ¬ g.h e.1 + g.h e.2 ≤ 0 ∧
    ((g.role e.1 = .plus ∧ g.role e.2 = .plus) ∨
     (g.role e.1 = .plus ∧ g.role e.2 = .idle) ∨
     (g.role e.1 = .idle ∧ g.role e.2 = .plus)) ∧ t.M e.1 e.2 ≠ 0)

def due (t : ParityInit.Table Nat F) (h : Nat → Lex P) (s : State) (e : Nat × Nat) :=
  deadline (frame u t.B h s) e.1 e.2

def step (t : ParityInit.Table Nat F) (h : Nat → Lex P) (s : State) : Option (Lex P) :=
  (best (usable u t h s) (due u t h s) (ParityPriceRun.panel t)).map
    (fun e => half sc (due u t h s e))

theorem first_price (e : Event u sc t δ) :
    physical u t (ParityGuard.advance (ParityPriceDigits.initial u sc t.B) δ).h δ =
      prices u sc t δ := by
  funext i
  rw [physical,←e.speed,height]
  grind

theorem first_df (e : Event u sc t δ) :
    DF u t (ParityGuard.advance (ParityPriceDigits.initial u sc t.B) δ).h δ := by
  unfold DF
  rw [first_price u sc e]
  exact e.dual

variable [DecidableEq P]

theorem first_ledger (v : Valid u sc t) (e : Event u sc t δ) :
    ParityInvariantPrice.Ledger u sc (drop P) t.B t.N t.M
      (physical u t (ParityGuard.advance (ParityPriceDigits.initial u sc t.B) δ).h δ) := by
  rw [first_price u sc e]
  exact ParityPriceRun.ledger u sc v e

variable [Std.IsLinearOrder P] [OrderedAdd P]
omit [DecidableEq P] [DecidableLE P] in
theorem history (law : Law u t.B h (ParityPricePlain.graph u t h τ) s) (nn : 0 ≤ τ)
    (hd : 0 < δ) (df' : DF u t (moved u t h s δ) (τ+δ))
    (xs ys : List Nat) (v : Nat) :
    ParityProgressRun.History (lines u) t.B S pair v
      ⟨xs,ys,[],cuts u t,t.M,physical u t h τ,fun _ => τ⟩
      ⟨xs,ys,[],cuts u t,t.M,physical u t (moved u t h s δ) (τ+δ),fun _ => τ+δ⟩
      [some ((frame u t.B h s).role v)] := by
  refine .next (.dual (us:=cuts u t) (zs:=[]) (δ:=δ) ?_) (.empty _)
  have ne : 0 ≤ τ+δ := by grind
  refine ⟨by simp,hd,ParityPricePlain.motion u law δ,⟨fun _ _ => ne,df'⟩,?_⟩
  change height S (cuts u t) (physical u t (moved u t h s δ) (τ+δ)) _ v =
    move _ (height S (cuts u t) (physical u t h τ) _ v) δ
  rw [normalise,normalise]
  rfl

theorem ledger (law : Law u t.B h (ParityPricePlain.graph u t h τ) s)
    (old : ParityInvariantPrice.Ledger u sc (drop P) t.B t.N t.M (physical u t h τ))
    (nn : 0 ≤ τ) (hd : 0 < δ) (df' : DF u t (moved u t h s δ) (τ+δ)) :
    ParityInvariantPrice.Ledger u sc (drop P) t.B t.N t.M
      (physical u t (moved u t h s δ) (τ+δ)) :=
  .edit old (history u law nn hd df' t.B t.N 0)



omit [OrderedAdd P] [DecidableEq P] in
theorem usable_iff (i j : Nat) : usable u t h s (i,j) = true ↔
    Candidate (frame u t.B h s) i j ∧ t.M i j ≠ 0 := by
  simp only [usable,decide_eq_true_eq,Candidate,Outside,Converging]
  grind

omit [DecidableEq P] in
theorem scanned (v : Valid u sc t) (e : First (frame u t.B h s) (limit []) t.M (δ+δ)) :
    step u sc t h s = some δ := by
  obtain ⟨i,j,c,q,nz⟩ := e.1.resolve_left (by simp [limit])
  obtain ⟨hi,hj⟩ := v.panel i j nz
  have inside : (i,j) ∈ ParityPriceRun.panel t := by simp [ParityPriceRun.panel,hi,hj]
  have ok := (usable_iff u (t:=t) (h:=h) (s:=s) i j).mpr ⟨c,nz⟩
  have result := best_spec (usable u t h s) (due u t h s) (ParityPriceRun.panel t)
  unfold step
  cases z : best (usable u t h s) (due u t h s) (ParityPriceRun.panel t) with
  | none => rw [z] at result; exact False.elim (result _ inside ok)
  | some p =>
    obtain ⟨x,y⟩ := p
    rw [z] at result
    obtain ⟨_,allow,least⟩ := result
    obtain ⟨can,entry⟩ := (usable_iff u x y).mp allow
    have lo : δ+δ ≤ due u t h s (x,y) := e.2 _ (.inr ⟨x,y,can,rfl,entry⟩)
    have hi' := least _ inside ok
    change due u t h s (i,j) = _ at q
    have a := halves sc (due u t h s (x,y))
    rw [Option.map_some]
    congr 1
    grind

#print axioms first_price
#print axioms first_df
#print axioms first_ledger
#print axioms history
#print axioms ledger
#print axioms usable_iff
#print axioms scanned
end ParityPriceClosed
