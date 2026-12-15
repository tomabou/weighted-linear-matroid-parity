import ForestAxes

/-!
A non-source block carries only ordinary, even digits. Recover this
property from the actual pair of trimmed arms: the abstract Post
record alone only requires the local digits to be small. Agreement of
the physical prices suffices to compare the two integer codes.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ForestChain ParityPriceRead ParityRoute
variable {F P : Type} {u : Input F P}

theorem normalEven {B ls : List Nat} {A : Nat → Prop} {f : Nat → Int}
    (h : Good ls (coeff B) A f) : code f ls % 2 = 0 := by
  cases ls with
  | nil => rfl
  | cons i is =>
    rw [ParityRoute.code]
    by_cases nz : f i ≠ 0
    · rw [(h.used _ nz).2.2,coeff]
      omega
    omega

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {c : Choice}
  {x y i j l : Nat} {xs ys : List Nat}

theorem Chosen.evenCode (h : Chosen w q i j x y xs ys)
    (np : q.parent ≠ none) (live : q.node.live l) :
    code (q.node.tag l) (ids u) % 2 = 0 := by
  have eq : i = j := Classical.byContradiction (fun ne =>
    np (Option.map_eq_none_iff.mp (h.parent.trans (ite_eq_right ne))))
  subst j
  have dis : ∀ k ∈ xs.map (block u), k ∉ ys.map (block u) := by
    rw [mapIds h.left,mapIds h.right]
    intro k hx hy
    exact (List.nodup_append.mp h.unique).2.2 k hx k hy rfl
  obtain ⟨A,a,m,lines,gate⟩ := arcAt h.left h.right h.same h.nonempty dis h.tight
  obtain ⟨inc,ne⟩ := (q.exactLive _).mp live
  have live' : a.close.live l := by
    refine ⟨(m.point _).mpr ((lines _).mpr ?_),?_⟩
    · simpa only [h.lines,consumed,ne_eq,not_true_eq_false,false_and,or_false] using inc
    intro e
    apply ne
    rw [h.gate,ite_eq_left rfl,e,gate]
  have first := a.closePrice m.pay m.entry m.exit l live'
  have second := q.price _ live
  obtain ⟨r,pr,ri⟩ := Option.map_eq_some_iff.mp (h.parent.trans (ite_eq_left rfl))
  rw [pr,Edit.base,ri] at second
  rw [←ParityPriceRead.decode sc second,ParityPriceRead.decode sc first]
  exact normalEven (a.closeNormal _ live')

#print axioms normalEven
#print axioms Chosen.evenCode

end ForestLine
