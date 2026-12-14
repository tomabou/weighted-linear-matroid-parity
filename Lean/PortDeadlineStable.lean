import PortDeadlineTree
/-! Left ties are stable, not an unconstrained choice of minimum.
The exact cached winner is the first leaf of globally least key in the
complete tree's left-to-right order. -/
namespace PortDeadlineStable
open Lean.Grind PortDeadlineTree
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {Q : Type} [LE Q] [DecidableLE Q] [Std.IsLinearOrder Q]

def leaves : Tree Q d → List (Entry Q)
  | .leaf x => x.toList
  | .fork _ a b => leaves a ++ leaves b

theorem mem_leaves (t : Tree Q d) (v : Entry Q) :
    v∈leaves t ↔ ∃ p, t.at p=some v := by
  induction t with
  | leaf x =>
    cases x with
    | none =>
      constructor
      · simp [leaves]
      · rintro ⟨p,h⟩; cases p; contradiction
    | some a =>
      constructor
      · intro h
        have eq : v=a := by simpa [leaves] using h
        exact ⟨.here,congrArg some eq.symm⟩
      · rintro ⟨p,h⟩
        cases p
        have eq : a=v := Option.some.inj h
        simpa [leaves] using eq.symm
  | fork m l r il ir =>
    rw [leaves,List.mem_append,il,ir]
    constructor
    · rintro (⟨p,h⟩|⟨p,h⟩)
      · exact ⟨.left p,h⟩
      · exact ⟨.right p,h⟩
    · rintro ⟨p,h⟩
      cases p with
      | left p => exact .inl ⟨p,h⟩
      | right p => exact .inr ⟨p,h⟩

theorem none_leaves (t : Tree Q d) (ok : t.Valid) (empty : t.best=none) : leaves t=[] := by
  cases e : leaves t with
  | nil => rfl
  | cons v vs =>
    have mem : v ∈ leaves t := by simp [e]
    obtain ⟨p,h⟩ := (mem_leaves t v).mp mem
    obtain ⟨w,none,_⟩ := t.best_good ok p h
    rw [empty] at none
    contradiction

variable [DecidableEq Q]

def same (v : Q) (x : Entry Q) := decide (x.1=v)

theorem found_first (t : Tree Q d) (ok : t.Valid) {w : Entry Q} (best : t.best=some w) :
    (leaves t).find? (same w.1)=some w := by
  induction t with
  | leaf b =>
    change b=some w at best
    simp [leaves,best,same]
  | fork a l r il ir =>
    obtain ⟨h,hl,hr⟩ := ok
    change a=some w at best
    rw [h] at best
    rw [leaves,List.find?_append]
    cases L : l.best with
    | none =>
      have vacant := none_leaves l hl L
      have next : r.best=some w := by
        rw [L] at best
        exact best
      simp [vacant,ir hr next]
    | some lval =>
      cases R : r.best with
      | none =>
        have exactL : l.best=some w := by
          rw [L,R] at best
          exact L.trans best
        simp [il hl exactL]
      | some rval =>
        have eqChoice : choose (some lval) (some rval)=some w := by rwa [L,R] at best
        change (if lval.1≤rval.1 then some lval else some rval)=some w at eqChoice
        by_cases le : lval.1≤rval.1
        · have eq : lval=w := Option.some.inj (by simpa [le] using eqChoice)
          have exactL : l.best=some w := L.trans (congrArg some eq)
          simp [il hl exactL]
        · have eq : rval=w := Option.some.inj (by simpa [le] using eqChoice)
          have exactR : r.best=some w := R.trans (congrArg some eq)
          have rej (e : Entry Q) (m : e∈leaves l) : same w.1 e=false := by
            obtain ⟨p,valid⟩ := (mem_leaves l e).mp m
            obtain ⟨q,hq,pq⟩ := l.best_good hl p valid
            have sameL : lval=q := Option.some.inj (L.symm.trans hq)
            by_cases eq' : e.1=w.1
            · have contradiction : lval.1≤rval.1 := by
                unfold beats at pq
                rw [sameL,eq,←eq']
                exact pq
              exact False.elim (le contradiction)
            · simp [same,eq']
          have empty : (leaves l).find? (same w.1)=none := List.find?_eq_none.mpr (fun e mem => by simp [rej e mem])
          simp [empty,ir hr exactR]

#print axioms found_first
end PortDeadlineStable
