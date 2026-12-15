import ParityPriceEvent
import ParityInvariantPrice

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Computable first-event scan. The shift and each source wrapping are
recorded explicitly in the chronology of the price ledger.
-/
namespace ParityPriceRun
open Lean.Grind ParityCode ParityPrice ParityPriceDigits ParityPad ParityCollision
  ParityDefect ParityGuard ParityDecode ParityBud ParityProgressNext
  ParityProgressSlope ParityShieldPort ParityProgressWitness ParityPriceMotion
  ParityPriceEvent ParityEnumerate ParityProgressEdit

variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]
    (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)

def panel := t.B.flatMap (fun i => t.N.map (fun j => (i,j)))

def usable (e : Nat × Nat) : Bool :=
  let g := initial u sc t.B
  decide (g.block e.1 ≠ g.block e.2 ∧ ¬ g.h e.1 + g.h e.2 ≤ 0 ∧
    ((g.role e.1 = .plus ∧ g.role e.2 = .plus) ∨
     (g.role e.1 = .plus ∧ g.role e.2 = .idle) ∨
     (g.role e.1 = .idle ∧ g.role e.2 = .plus)) ∧ t.M e.1 e.2 ≠ 0)

def due (e : Nat × Nat) := deadline (initial u sc t.B) e.1 e.2

def step : Option (Lex P) := (best (usable u sc t) (due u sc t) (panel t)).map
    (fun e => half sc (due u sc t e))

variable [Std.IsLinearOrder P] [OrderedAdd P] {t} {δ : Lex P}

omit [OrderedAdd P] in
theorem usable_iff (i j : Nat) : usable u sc t (i,j) = true ↔
    Candidate (initial u sc t.B) i j ∧ t.M i j ≠ 0 := by
  simp only [usable,decide_eq_true_eq,Candidate,Outside,Converging]
  grind

theorem scanned (v : Valid u sc t) (e : Event u sc t δ) : step u sc t = some δ := by
  obtain ⟨i,j,c,h,nz⟩ := e.first.1.resolve_left (by simp [limit])
  obtain ⟨hi,hj⟩ := v.panel i j nz
  have inside : (i,j) ∈ panel t := by simp [panel,hi,hj]
  have ok := (usable_iff u sc (t:=t) i j).mpr ⟨c,nz⟩
  have result := best_spec (usable u sc t) (due u sc t) (panel t)
  unfold step
  cases s : best (usable u sc t) (due u sc t) (panel t) with
  | none => rw [s] at result; exact False.elim (result _ inside ok)
  | some p =>
    obtain ⟨x,y⟩ := p
    rw [s] at result
    obtain ⟨_,allow,least⟩ := result
    obtain ⟨can,entry⟩ := (usable_iff u sc x y).mp allow
    have lo : δ+δ ≤ due u sc t (x,y) := e.first.2 _ (.inr ⟨x,y,can,rfl,entry⟩)
    have hi' := least _ inside ok
    change due u sc t (i,j) = _ at h
    have a := halves sc (due u sc t (x,y))
    rw [Option.map_some]
    congr 1
    grind

variable [LT P] [Std.LawfulOrderLT P]

theorem found (even : u.m % 2 = 0) (pos : 0 < defect t.B (lines u)) (v : Valid u sc t) :
    ∃ δ, step u sc t = some δ ∧ Event u sc t δ := by
  obtain ⟨δ,e⟩ := beginning u sc even pos v
  exact ⟨δ,scanned u sc v e,e⟩

omit [DecidableLE P] [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] [Std.IsLinearOrder P] [DecidableEq F] in
theorem install (xs ys : List Nat) (v : Nat) (cs : List Nat)
    (a : Nat → Lex P) {b : Board Nat Nat F (Lex P)} {rs : List (Option Role)}
    (tail : ParityProgressRun.History (lines u) t.B S pair v
      ⟨xs,ys,[],cs,t.M,a,fun _ => 0⟩ b rs) :
    ParityProgressRun.History (lines u) t.B S pair v
      ⟨xs,ys,[],[],t.M,a,fun _ => 0⟩ b ((List.replicate cs.length none)++rs) := by
  induction cs generalizing rs with
  | nil => simpa
  | cons k ks ih =>
    have next : ParityProgressRun.History (lines u) t.B S pair v
        ⟨xs,ys,[],ks,t.M,a,fun _ => 0⟩ b (none::rs) :=
      .next (.makeSource (k:=k) rfl) tail
    rw [List.length_cons,List.replicate_succ',List.append_assoc]
    exact ih next

omit [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem history (e : Event u sc t δ) (xs ys : List Nat) (v : Nat) :
    ParityProgressRun.History (lines u) t.B S pair v
      ⟨xs,ys,[],[],t.M,(initial u sc t.B).h,fun _ => 0⟩
      ⟨xs,ys,[],cuts u t,t.M,prices u sc t δ,fun _ => δ⟩
      ((List.replicate (cuts u t).length none)++[some (role u t.B v)]) := by
  apply install u _ _ _ _ _
  refine .next (.dual (us:=cuts u t) (zs:=[]) (δ:=δ) ?_) (.empty _)
  refine ⟨by simp,e.pos,ParityPriceMotion.motion u t.B _ (nodup u t) _ δ,
    ⟨fun _ _ => (Std.LawfulOrderLT.lt_iff _ _ |>.mp e.pos).1,e.dual⟩,?_⟩
  change height S (cuts u t) (prices u sc t δ) _ v = move _ (height S (cuts u t) _ _ v) δ
  rw [e.speed]
  have z : depth S (fun _ => (0:Lex P)) (cuts u t) v = 0 := by
    rw [depth_eq _ (nodup u t)]; split <;> rfl
  rw [height,z,show (initial u sc t.B).h v - 0 = (initial u sc t.B).h v by grind]
  rfl

variable [DecidableEq P]
omit [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem ledger (v : Valid u sc t) (e : Event u sc t δ) :
    ParityInvariantPrice.Ledger u sc (drop P) t.B t.N t.M (prices u sc t δ) :=
  .edit (.first (halves sc) (project u sc) v) (history u sc e t.B t.N 0)

#print axioms usable_iff
#print axioms scanned
#print axioms found
#print axioms install
#print axioms history
#print axioms ledger
end ParityPriceRun
