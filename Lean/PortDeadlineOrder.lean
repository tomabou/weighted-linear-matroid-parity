import PortDeadlineTree
/-! Abstract exact sorted stream from successive indexed tree deletions.
This proof uses the actual winner, not any property of its linear order tie
rank. The physical extraction exposes this same deletion and record label. -/
namespace PortDeadlineOrder
open Lean.Grind PortDeadlineTree
set_option linter.unusedSectionVars false
variable {Q : Type} [LE Q] [DecidableLE Q] [Std.IsLinearOrder Q]

def Tree.count : Tree Q d → Nat
  | .leaf e => e.toList.length
  | .fork _ a b => Tree.count a + Tree.count b

theorem Tree.nonempty (t : Tree Q d) (p : Route d) {e : Entry Q}
    (live : t.at p=some e) : 0<Tree.count t := by
  induction t with
  | leaf v => cases p; change v=some e at live; simp [Tree.count,live]
  | fork _ l r il ir =>
    cases p with
    | left q =>
      have h := il q live
      change 0<Tree.count l+Tree.count r
      omega
    | right q =>
      have h := ir q live
      change 0<Tree.count l+Tree.count r
      omega

theorem Tree.count_remove (t : Tree Q d) (p : Route d) {e : Entry Q}
    (live : t.at p=some e) : Tree.count ((t.set p none).1)+1=Tree.count t := by
  induction t with
  | leaf v => cases p; change v=some e at live; simp [Tree.count,Tree.set,live]
  | fork _ l r il ir =>
    cases p with
    | left q =>
      have h := il q live
      change Tree.count ((l.set q none).1)+Tree.count r+1=Tree.count l+Tree.count r
      omega
    | right q =>
      have h := ir q live
      change Tree.count l+Tree.count ((r.set q none).1)+1=Tree.count l+Tree.count r
      omega

theorem Tree.count_empty (t : Tree Q d) (all : ∀ p, t.at p=none) : Tree.count t=0 := by
  induction t with
  | leaf v =>
    have e : v=none := all .here
    simp [Tree.count,e]
  | fork _ l r il ir =>
    have h := il (fun p => all (.left p))
    have j := ir (fun p => all (.right p))
    simp [Tree.count,h,j]

inductive Stream : Tree Q d → List (Entry Q) → Prop where
  | stop {t : Tree Q d} : (∀ p, t.at p=none) → Stream t []
  | take {t : Tree Q d} {v : Entry Q} {rest : List (Entry Q)} (p : Route d) :
    t.best=some v → t.at p=some v → Stream ((t.set p none).1) rest → Stream t (v::rest)

theorem Stream.count {t : Tree Q d} {xs : List (Entry Q)} (h : Stream t xs) :
    xs.length=Tree.count t := by
  induction h with
  | stop h => exact (Tree.count_empty _ h).symm
  | take p _ live _ ih => rw [List.length_cons,ih,Tree.count_remove _ p live]

theorem Stream.mem_iff {t : Tree Q d} {xs : List (Entry Q)} (h : Stream t xs) (e : Entry Q) :
    e∈xs ↔ ∃ p, t.at p=some e := by
  induction h with
  | stop all => simp [all]
  | @take t a rest p best live restH ih =>
    rw [List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨q,hq⟩)
      · exact ⟨p,live⟩
      · rw [Tree.set_at] at hq
        split at hq
        · contradiction
        · exact ⟨q,hq⟩
    · rintro ⟨q,hq⟩
      by_cases eq : p=q
      · subst q
        rw [live,Option.some.injEq] at hq
        left
        exact hq.symm
      · right
        exact ⟨q,by rw [Tree.set_at,ite_eq_right eq];exact hq⟩

theorem Stream.sorted {t : Tree Q d} {xs : List (Entry Q)} (h : Stream t xs) (ok : t.Valid) :
    xs.Pairwise (fun a b => a.1≤b.1) := by
  induction h with
  | stop => exact .nil
  | @take t v rest p best live tail ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih (t.set_valid p none ok)⟩
    intro e mem
    obtain ⟨q,hq⟩ := (tail.mem_iff e).mp mem
    have hue : t.at q=some e := by
      rw [Tree.set_at] at hq
      split at hq
      · contradiction
      · exact hq
    obtain ⟨k,hk,sm⟩ := t.best_good ok q hue
    rw [best,Option.some.injEq] at hk
    exact hk ▸ sm

theorem someStream (t : Tree Q d) (ok : t.Valid) : ∃ xs, Stream t xs := by
  have build (n : Nat) : ∀ a : Tree Q d, Tree.count a=n → a.Valid → ∃ xs, Stream a xs := by
    induction n with
    | zero =>
      intro a cnt _
      refine ⟨[],.stop ?_⟩
      intro p
      cases h : a.at p with
      | none => rfl
      | some e => have := Tree.nonempty a p h; omega
    | succ n ih =>
      intro a cnt inv
      cases b : a.best with
      | none =>
        have all (p : Route d) : a.at p=none := by
          cases q : a.at p with
          | none => rfl
          | some e =>
            obtain ⟨_,no,_⟩ := a.best_good inv p q
            rw [b] at no
            contradiction
        have := Tree.count_empty a all
        omega
      | some e =>
        obtain ⟨p,live⟩ := a.best_present inv b
        have short := Tree.count_remove a p live
        obtain ⟨xs,take⟩ := ih _ (by omega) (a.set_valid p none inv)
        exact ⟨e::xs,.take p b live take⟩
  exact build (Tree.count t) t rfl ok

#print axioms Stream.count
#print axioms Stream.mem_iff
#print axioms Stream.sorted
#print axioms someStream
end PortDeadlineOrder
