import PortDeadlineStable

/-! Changing a lane's key in place can invalidate caches on its root
path, but it cannot invalidate any sibling subtree. Only that path must
be repaired. This is why no fresh queue record is needed per pop. -/
namespace PortLaneRekey
open Lean.Grind PortDeadlineTree
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {Q : Type} [LE Q] [DecidableLE Q] [Std.IsLinearOrder Q]

def changeEntry (f : Entry Q → Entry Q) : Tree Q d → Tree Q d
  | .leaf z => .leaf (z.map f)
  | .fork b l r => .fork (b.map f) (changeEntry f l) (changeEntry f r)

theorem unchanged (t : Tree Q d) (valid : t.Valid) (f : Entry Q → Entry Q)
    (id : ∀ p v, t.at p=some v → f v=v) : changeEntry f t=t := by
  induction t with
  | leaf x =>
    cases x with
    | none => rfl
    | some v =>
      have e := id .here v rfl
      simp [changeEntry,e]
  | fork b l r il ir =>
    obtain ⟨winner,a,c⟩ := valid
    have pl := il a (fun p v eq => id (.left p) v eq)
    have pr := ir c (fun p v eq => id (.right p) v eq)
    have best : b.map f=b := by
      cases h : b with
      | none => rfl
      | some v =>
        have eq : (Tree.fork b l r).best=some v := h
        obtain ⟨p,mem⟩ := (Tree.fork b l r).best_present ⟨winner,a,c⟩ eq
        simp [id p v mem]
    simp only [changeEntry,best,pl,pr]

theorem safe (t : Tree Q d) (valid : t.Valid) (p : Route d) (f : Entry Q → Entry Q)
    (fixed : ∀ q, q≠p → ∀ v, t.at q=some v → f v=v) :
    (changeEntry f t).Prepared p := by
  induction t with
  | leaf x => cases p;trivial
  | fork v l r il ir =>
    obtain ⟨_,lv,rv⟩ := valid
    cases p with
    | left p =>
      have stays : changeEntry f r=r := unchanged r rv f
        (fun q w h => fixed (.right q) (by intro impossible;cases impossible) w h)
      change (changeEntry f l).Prepared p ∧ (changeEntry f r).Valid
      rw [stays]
      exact ⟨il lv p (fun q h w e => fixed (.left q) (by simpa using h) w e),rv⟩
    | right p =>
      have stays : changeEntry f l=l := unchanged l lv f
        (fun q w h => fixed (.left q) (by intro impossible;cases impossible) w h)
      change (changeEntry f l).Valid ∧ (changeEntry f r).Prepared p
      rw [stays]
      exact ⟨lv,ir rv p (fun q h w e => fixed (.right q) (by simpa using h) w e)⟩

theorem repaired (t : Tree Q d) (ok : t.Valid) (p : Route d) (f : Entry Q → Entry Q)
    (fixed : ∀ q, q≠p → ∀ v, t.at q=some v → f v=v) (head : Option (Entry Q)) :
    ((changeEntry f t).set p head).1.Valid :=
  (changeEntry f t).repair_valid p head (safe t ok p f fixed)

theorem set_eq (t : Tree Q d) (valid : t.Valid) (p : Route d) (f : Entry Q → Entry Q)
    (fixed : ∀ q, q≠p → ∀ v, t.at q=some v → f v=v) (x : Option (Entry Q)) :
    ((changeEntry f t).set p x).1=(t.set p x).1 := by
  induction t with
  | leaf x₀ => cases p; rfl
  | fork v l r il ir =>
    obtain ⟨_,lv,rv⟩ := valid
    cases p with
    | left p =>
      have stays : changeEntry f r=r := unchanged r rv f
        (fun q w h => fixed (.right q) (by intro impossible;cases impossible) w h)
      have path := il lv p (fun q h w e => fixed (.left q) (by simpa using h) w e)
      simp only [changeEntry,Tree.set,stays]
      rw [path]
    | right p =>
      have stays : changeEntry f l=l := unchanged l lv f
        (fun q w h => fixed (.left q) (by intro impossible;cases impossible) w h)
      have path := ir rv p (fun q h w e => fixed (.right q) (by simpa using h) w e)
      simp only [changeEntry,Tree.set,stays]
      rw [path]

#print axioms set_eq
#print axioms repaired
end PortLaneRekey
