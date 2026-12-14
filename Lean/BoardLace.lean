import BoardRelay
/-!
The one-child arm after an actual retirement. The whole old owner key
is retained; its input and output are replaced by the two distinct
survivors. Children formerly pointing at the now missing bud point at
the chosen output instead. All other parent addresses and depths are
left unchanged. The price and catalogue proofs work in both orientations.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityCode ParityPrice ParityGuard ForestChain
variable {P : Type} {a : Book P} {d e p i j r z k : Nat}

def reroute (d p z : Nat) := if z = d then p else z

def lace (a : Book P) (d e p : Nat) : Book P :=
  {a with
    g := {a.g with
      role := fun i => if a.g.block i = a.g.block d then
        if i = p then .plus else .minus else a.g.role i}
    gate := fun k => if k = a.g.block d then e else a.gate k
    prev := fun k => (a.prev k).map (reroute d p)
    candidate := fun i => if a.g.block i = a.g.block d then decide (i = p ∨ i = e)
      else a.candidate i}

variable [IntModule P] [LE P] {sc : Scalars P}

structure Lace (a : Book P) (sc : Scalars P) (d r e p : Nat) : Prop where
  book : a.Catalogue sc
  reverse : a.ReverseAt sc d
  parent : a.prev (a.g.block d) = some r
  input : a.g.block e = a.g.block d
  output : a.g.block p = a.g.block d
  different : e ≠ p
  tight : a.g.h r + a.g.h e = 0
  same : a.g.h p = a.g.h d

namespace Lace
variable (l : a.Lace sc d r e p)
include l

theorem old : a.g.role d = .plus := by
  obtain ⟨_,h⟩ := l.reverse
  exact ((h.names _).mpr rfl).1

theorem leader : a.g.role r = .plus ∧ a.g.block r ≠ a.g.block d := by
  have u := l.book.parent _ _ l.old l.parent
  exact ⟨u.1,fun x => Nat.ne_of_lt u.2.1 (congrArg a.depth x)⟩

theorem next : (a.lace d e p).prev (a.g.block d) = some r := by
  have ne : r ≠ d := fun eq => l.leader.2 (congrArg a.g.block eq)
  simp [lace,l.parent,reroute,ne]

theorem name (z : Nat) :
    a.g.block (reroute d p z) = a.g.block z ∧ a.g.h (reroute d p z) = a.g.h z := by
  unfold reroute
  split
  next eq => subst z; exact ⟨l.output,l.same⟩
  exact ⟨rfl,rfl⟩

theorem plus : (a.lace d e p).g.role p = .plus := by
  simp [lace,l.output]

theorem pass (mz : a.g.role z = .plus) :
    (a.lace d e p).g.role (reroute d p z) = .plus := by
  by_cases h : z = d
  · rw [reroute,ite_eq_left h]
    exact l.plus
  obtain ⟨_,u⟩ := l.reverse
  have off : a.g.block z ≠ a.g.block d := fun hit => h ((u.names z).mp ⟨mz,hit⟩)
  simp [lace,reroute,h,off,mz]

theorem origin (k : Nat) :
    (a.lace d e p).input ((a.lace d e p).prev k) = a.input (a.prev k) := by
  change (a.lace d e p).input ((a.prev k).map (reroute d p)) = _
  cases a.prev k with
  | none => rfl
  | some z => exact (l.name z).2

omit l [IntModule P] [LE P] in
theorem away (out : a.g.block i ≠ a.g.block d) :
    (a.lace d e p).g.role i = a.g.role i ∧
    (a.lace d e p).candidate i = a.candidate i := by simp [lace,out]

omit l [IntModule P] [LE P] in
theorem apart (off : k ≠ a.g.block d) :
    ((a.lace d e p).At k i ↔ a.At k i) ∧
    ((a.lace d e p).Exposed k i ↔ a.Exposed k i) := by
  by_cases m : a.g.block i = k
  · have n : a.g.block i ≠ a.g.block d := fun eq => off (m.symm.trans eq)
    simp [At,Exposed,lace,n]
  simp [At,Exposed,lace,m]

theorem maintain (off : k ≠ a.g.block d) (c : a.Card sc k) :
    (a.lace d e p).Card sc k := by
  have ng : (a.lace d e p).gate k = a.gate k := by simp [lace,off]
  have par : (a.lace d e p).prev k ≠ none ↔ a.prev k ≠ none := by
    simp [lace]
  rcases c with ⟨n,b⟩|⟨z,n,b⟩
  · refine .inl ⟨n,?_,?_,?_,fun x => b.normal (par.mp x)⟩
    · exact fun i => (b.names i).trans (apart (e:=e) (p:=p) off).1.symm
    · intro i
      rw [(apart off).2,par,ng]
      exact b.ports i
    · rw [l.origin]; exact b.price
  refine .inr ⟨z,n,par.mpr b.parent,?_,?_,b.stem,?_,b.price,b.normal⟩
  · exact fun i => (apart (e:=e) (p:=p) off).1.trans (b.names i)
  · exact fun i => (apart (e:=e) (p:=p) off).2.trans (b.ports i)
  · rw [ng]; exact b.entry

theorem node : (a.lace d e p).Card sc (a.g.block d) := by
  obtain ⟨n,b⟩ := l.reverse
  let out : Node Nat a.ls (a.Own (a.g.block d)) := {
    live := fun i => i = p
    tag := fun _ => n.tag (a.entry d)
    good := fun _ _ => n.good _ b.entry
    sep := fun _ _ u v _ => u.trans v.symm }
  refine .inl ⟨out,?_,?_,?_,?_⟩
  · intro i
    change i = p ↔ _
    constructor
    · rintro rfl
      exact ⟨l.plus,l.output⟩
    rintro ⟨sx,eq⟩
    change a.g.block i = a.g.block d at eq
    simp [lace,eq] at sx
    exact sx
  · intro i
    rw [l.next]
    change _ ↔ i = p ∨ _
    by_cases eq : a.g.block i = a.g.block d
    · simp [Exposed,lace,eq]
    have np : i ≠ p := fun q => eq (q ▸ l.output)
    have ne : i ≠ e := fun q => eq (q ▸ l.input)
    simp [Exposed,lace,eq,np,ne]
  · intro i mi
    change i = p at mi
    subst i
    rw [l.next]
    have prev := (l.book.parent _ _ l.old l.parent).2.2.2
    change a.g.h r + a.g.h (a.entry d) = 0 at prev
    change ParityPriceRead.Enc sc (a.g.h p - a.g.h r) _
    rw [show a.g.h p - a.g.h r = a.g.h (a.entry d) - -a.g.h d by
      have := l.same; grind only]
    exact b.price _ b.entry
  intro _
  exact fun _ _ => b.normal _ b.entry

theorem catalogue : (a.lace d e p).Catalogue sc := by
  constructor
  · intro i hi
    change (a.lace d e p).Card sc (a.g.block i)
    by_cases eq : a.g.block i = a.g.block d
    · rw [eq]; exact l.node
    exact l.maintain eq (l.book.card _ ((away eq).1.symm.trans hi))
  intro i z hi par
  by_cases eq : a.g.block i = a.g.block d
  · change (a.lace d e p).prev (a.g.block i) = some z at par
    rw [eq,l.next] at par
    cases par
    have lead := l.book.parent _ _ l.old l.parent
    have new : (a.lace d e p).g.role r = .plus := (away l.leader.2).1.trans lead.1
    have down : (a.lace d e p).g.role e ≠ .plus := by simp [lace,l.input,l.different]
    refine ⟨new,?_,?_,?_⟩
    · change a.depth (a.g.block r) < a.depth (a.g.block i)
      rw [eq]; exact lead.2.1
    · simpa [lace,eq] using down
    · simpa [lace,eq] using l.tight
  have old := (away (e:=e) (p:=p) eq).1.symm.trans hi
  change (a.prev (a.g.block i)).map (reroute d p) = some z at par
  obtain ⟨u,pr,rfl⟩ := Option.map_eq_some_iff.mp par
  obtain ⟨mz,lt,no,fee⟩ := l.book.parent _ _ old pr
  have out := (l.book.entrance old pr).2
  have dif : a.g.block (a.gate (a.g.block i)) ≠ a.g.block d := fun t => eq (out.symm.trans t)
  refine ⟨l.pass mz,?_,?_,?_⟩
  · change a.depth (a.g.block (reroute d p u)) < _
    rw [(l.name u).1]; exact lt
  · simpa [lace,eq,dif] using no
  · simpa [lace,eq,(l.name u).2] using fee

#print axioms maintain
#print axioms node
#print axioms catalogue
end Lace
end ForestLine.Executable.Book
