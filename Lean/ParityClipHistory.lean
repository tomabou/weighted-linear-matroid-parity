import ParityClipGraft

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Supply the actual intervening edits for watched vertices in
unchanged-index intervals. The only exceptional donor is the omitted
vertex itself. -/
namespace ParityClipGraft
open Lean.Grind ParityLayout ParityBud ParityProjection ParityGuard
  ParityProgressRun ParityProgressEdit ParityTermination

variable {V K F P J : Type} {C D : V → V → F} {v : V}
  {S : K → V → Bool} {q : K → P} {cs ds : List K} {a : V → P}
  {h : Frame V J P} {buds pts xs ys R B : List V} {G : Pairs V}
  {t : K → V × V} {gs : List (Op V)}
  [Field F] [IntModule P] [DecidableEq V]

omit [IntModule P] in
theorem single_repair (C : V → V → F) (e : Op V) :
    perform C e =
      if e.row then turn (repair (turn C) e.r e.d (fun j => decide (j=e.y)))
               else repair C e.r e.d (fun j => decide (j=e.y)) := by
  funext i j
  cases hw : e.row <;> simp [perform,hw,repair,turn,col,schur] <;> grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem middle (run : Replay h buds pts C gs)
    (layout : (v::(xs++ys)).Perm (R ++ ends (ds.map t)))
    (row : ∀ i ∈ xs, h.pos i = true) (col : ∀ i ∈ ys, h.pos i = false)
    (dummy : ∀ d ∈ buds, d ∈ ends (ds.map t))
    (watch : v ∈ buds → h.role v ≠ .minus) :
    History G B S t v ⟨xs,ys,ds,cs,C,a,q⟩ ⟨xs,ys,ds,cs,runAll C gs,a,q⟩
      (List.replicate gs.length none) := by
  induction run with
  | empty => exact .empty _
  | @cons A e es x _ ih =>
    have inxy := layout.mem_iff.mpr (List.mem_append_right R (dummy _ x.bud))
    have ne : e.d ≠ v := by
      intro eq
      exact watch (eq ▸ x.bud) (eq ▸ x.down)
    obtain live|live := List.mem_append.mp ((List.mem_cons.mp inxy).resolve_left ne)
    all_goals
      have other : e.d ≠ e.y := by have := x.ysend; have := x.down; grind
      have donor : if e.row then e.d ∈ xs else e.d ∈ ys := by
        rw [←x.axis]
        first | rw [row _ live]; exact live | rw [col _ live]; exact live
      have graft := Event.shear (G:=G) (B:=B) (S:=S) (t:=t) (v:=v)
        (b:=⟨xs,ys,ds,cs,A,a,q⟩) e.r e.d (fun j => decide (j=e.y)) e.row
        (by simp [other]) donor
      rw [List.length_cons,List.replicate_succ]
      apply History.next _ ih
      rw [single_repair]
      exact graft

variable [DecidableEq F] [DecidableEq P]

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem history_of_bud (p : Prices h pts S cs a q) (hz : Front h pts C)
    (run : Batches h buds pts (sep S q cs) a C D)
    (layout : (v::(xs++ys)).Perm (R ++ ends (ds.map t)))
    (row : ∀ i ∈ xs, h.pos i = true) (col : ∀ i ∈ ys, h.pos i = false)
    (dummy : ∀ d ∈ buds, d ∈ ends (ds.map t))
    (watch : v ∈ buds → h.role v ≠ .minus) :
    ∃ es, History G B S t v ⟨xs,ys,ds,cs,C,a,q⟩ ⟨xs,ys,ds,cs,D,a,q⟩ es := by
  obtain ⟨gs,actions,rfl⟩ := replay p hz run
  exact ⟨_,middle actions layout row col dummy watch⟩

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem history (p : Prices h pts S cs a q) (hz : Front h pts C)
    (run : Batches h buds pts (sep S q cs) a C D)
    (layout : (v::(xs++ys)).Perm (R ++ ends (ds.map t)))
    (row : ∀ i ∈ xs, h.pos i = true) (col : ∀ i ∈ ys, h.pos i = false)
    (dummy : ∀ d ∈ buds, d ∈ ends (ds.map t)) (watch : v ∉ buds) :
    ∃ es, History G B S t v ⟨xs,ys,ds,cs,C,a,q⟩ ⟨xs,ys,ds,cs,D,a,q⟩ es :=
  history_of_bud p hz run layout row col dummy (fun m => False.elim (watch m))

#print axioms single_repair
#print axioms middle
#print axioms history_of_bud
#print axioms history
end ParityClipGraft
