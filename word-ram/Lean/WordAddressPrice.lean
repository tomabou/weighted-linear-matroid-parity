import WordAllocator
namespace WordOrbit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

namespace Address
open ParityBud (ends)
variable {w v : Books P} {s : Frontline F P} {i j t d top : Nat} {name : Nat→Nat}

theorem flat (w : Books P) (A : Desk F P) (c : Cutout) (t d : Nat) (e : Desk.Response)
    (h : (w.respond A c t d e).cs=w.cs) :
    (w.respond A c t d e).ds=w.ds := by
  cases e with
  | swing | scrub => rfl
  | fuse =>
    simp only [Books.respond,Books.folder] at *
    cases b : A.s.before c with
    | none => rfl
    | some r => rw [b] at h; exact False.elim (by
        have l := congrArg List.length h
        change (Desk.spare w.cs::w.cs).length=w.cs.length at l
        rw [List.length_cons] at l;omega)

theorem tag (p : Priced s w v D E) (m : s.desk.meet=some (i,j)) (h : reward E<reward D+2) :
    v.cs=w.cs := by
  unfold Priced at p
  by_cases e : v.cs=w.cs
  · exact e
  rw [ite_eq_right e] at p
  have := p i j m;omega

theorem noNew (p : Debit a D y E b) (h : reward E<reward D+2) :
    ends y.book.ds ⊆ ends x.book.ds := by
  cases p.event with
  | edit _ paid =>
    change ends (x.book.next x.line).ds ⊆ _
    unfold Books.next
    cases m : x.line.desk.meet with
    | none => exact List.Subset.refl _
    | some z =>
      have e := tag paid (i:=z.1) (j:=z.2) m h
      unfold Books.next at e
      rw [m] at e
      exact (congrArg ends (flat _ _ _ _ _ _ e)) ▸ List.Subset.refl _
  | join hit _ _ paid =>
    have e := tag paid hit h
    exact (congrArg ends (flat _ _ _ _ _ _ e)) ▸ List.Subset.refl _
  | rise | pulse => exact List.Subset.refl _
  | @release δ l q t d k E closed _ _ _ _ _ _ old paid =>
    obtain ⟨pre,r,y,xs,app,tree,_,_,_,_,cold,_⟩:=old.split.detail
    change ends q.result.book.ds ⊆ _
    cases spent : q.result.spent with
    | false =>
      rw [(cold spent).2.1]
      exact erase (x.book.tick x.pre.line.desk x.pre.line.mark δ) k
    | true =>
      unfold Finished at paid
      rw [ite_eq_left spent] at paid
      obtain ⟨pre,r,y,xs,app,tree,_,_,_,fee⟩:=paid
      omega

theorem charge (p : Debit a D y E b) : (fresh x y).length+reward D≤reward E := by
  obtain ⟨_,_,fee⟩ := slip p
  by_cases low : reward E<reward D+2
  · have empty : fresh x y=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i m
      obtain ⟨m,n⟩ := List.mem_filter.mp m
      apply (_root_.of_decide_eq_true n : i∉axes x)
      apply a.state.mounted.st.rowOrder.mem_iff.mpr
      rcases List.mem_append.mp (p.after.state.mounted.st.rowOrder.mem_iff.mp m) with real|dummy
      · exact List.mem_append_left _ real
      exact List.mem_append_right _ (noNew p low dummy)
    rw [empty,List.length_nil];omega
  have := pair p;omega

def Room (u : Input F P) (D : Record) (top : Nat) := top≤6*grand u+reward D
theorem Room.next (h : Room u D top) (p : Debit a D y E b) :
    Room u E (top+(fresh x y).length) := by
  have := charge p
  unfold Room at *;omega

theorem Room.init (a : Ready sc u x) (track : Tracked u x D) :
    Room u D (axes x).length := by
  obtain ⟨_,active⟩ := track
  exact Nat.le_trans (a.state.bounded active).2 (Nat.le_add_right _ _)

theorem Room.bound (h : Room u D top) (track : Tracked u x D) : top≤18*grand u := by
  obtain ⟨_,active⟩ := track
  have := active.rewardBound
  unfold Room at h;omega

#print axioms charge
#print axioms Room.bound
end Address
end WordOrbit
