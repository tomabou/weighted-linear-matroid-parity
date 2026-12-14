import PortCueCanonical

/-! Logical sparse claims survive an automatic materialization even
when the corresponding coefficients are physically reset. Validate
grafts against the claim owner, not against a currently vacant cell.
The same invariant also deletes all claims of an explicitly retired
donor. -/
namespace PortCue
open Lean.Grind FiveStore
open FiveStoreLayout (Claims Book record Allowed Separate)
open PortOwnership (Rules Single Free Claims)
open FiveRoundsWork (Batch)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500

variable {F : Type}
structure Tracked (q : FiveStoreLayout.Claims) (f : Rules) : Prop where
  sites : ∀ a∈q,∀ i∈a.2,f i a.1
  bare : ∀ a∈q,Free f a.1

structure ClaimOwners (q : Book) (f : Rules) : Prop where
  row : Tracked q.left f
  col : Tracked q.right f

theorem ClaimOwners.empty {f : Rules} : ClaimOwners FiveStoreLayout.empty f := by
  have empty : Tracked [] f :=
    ⟨(fun _ h=>nomatch h),(fun _ h=>nomatch h)⟩
  exact ⟨empty,empty⟩

theorem Tracked.mono {q : FiveStoreLayout.Claims} {f g : Rules}
    (h : Tracked q f) (sub : ∀ i d,f i d→g i d)
    (bare : ∀d,Free f d→Free g d) : Tracked q g :=
  ⟨fun _ m _ k=>sub _ _ (h.sites _ m _ k),fun d m=>bare _ (h.bare d m)⟩

theorem Tracked.drop {q : FiveStoreLayout.Claims} {f g : Rules} {d : Nat}
    (h : Tracked q f) (sub : ∀ i e,e≠d→f i e→g i e)
    (bare : ∀e,e≠d→Free f e→Free g e) :
    Tracked (FiveStoreLayout.removeBud q d) g := by
  refine ⟨?_,?_⟩
  · intro a m i k
    obtain ⟨old,keep⟩ := List.mem_filter.mp m
    exact sub _ _ (decide_eq_true_eq.mp keep) (h.sites a old _ k)
  intro a m
  obtain ⟨old,keep⟩ := List.mem_filter.mp m
  exact bare _ (decide_eq_true_eq.mp keep) (h.bare a old)

theorem ClaimOwners.mono {q : Book} {f g : Rules}
    (h : ClaimOwners q f) (sub : ∀i d,f i d→g i d) (bare : ∀d,Free f d→Free g d) :
    ClaimOwners q g :=
  ⟨h.row.mono sub bare,h.col.mono sub bare⟩

theorem ClaimOwners.retire {q : Book} {f g : Rules} {d : Nat}
    (h : ClaimOwners q f) (sub : ∀ i e,e≠d→f i e→g i e)
    (bar : ∀ e,e≠d→Free f e→Free g e)
    (rowEq : ∀ i e,f i e→g i e)
    (allBare : ∀ e,Free f e→Free g e)
    (row : Bool) :
    ClaimOwners (record q (if row then Op.retireRow (F:=F) d else .retireCol d)) g := by
  cases row
  · exact ⟨h.row.mono rowEq allBare,h.col.drop sub bar⟩
  exact ⟨h.row.drop sub bar,h.col.mono rowEq allBare⟩

theorem cleanDonor {q : FiveStoreLayout.Claims} {rules : Rules} {d : Nat} {H : List Nat}
    (h : Tracked q rules) (single : Single rules) (free : Free rules d)
    (claim : PortOwnership.Claims rules d H) : FiveStoreLayout.Disjoint q d H := by
  refine ⟨fun m=>free d (claim d m),?_⟩
  intro a ha
  by_cases eq : a.1=d
  · exact .inl eq
  refine .inr ?_
  intro i hi r
  rcases List.mem_cons.mp hi with rfl|inH
  · rcases List.mem_cons.mp r with e|old
    · exact eq e.symm
    exact free _ (h.sites a ha _ old)
  rcases List.mem_cons.mp r with rfl|old
  · exact h.bare a ha _ (claim _ inH)
  exact eq (single _ _ _ (h.sites a ha _ old) (claim _ inH))

theorem ClaimOwners.add {q : Book} {rules : Rules}
    (h : ClaimOwners q rules) (single : Single rules)
    (g : Batch) (free : Free rules g.d)
    (target : PortOwnership.Claims rules g.d g.body) :
    Allowed q (opcode F g) ∧ ClaimOwners (record q (opcode F g)) rules := by
  have keep {cs : FiveStoreLayout.Claims} (t : Tracked cs rules) : Tracked ((g.d,g.body)::cs) rules := by
    refine ⟨?_,?_⟩
    · intro a aIn i hi
      rcases List.mem_cons.mp aIn with rfl|aa
      · exact target _ hi
      exact t.sites a aa _ hi
    intro a aIn
    rcases List.mem_cons.mp aIn with rfl|aa
    · exact free
    exact t.bare a aa
  obtain ⟨b,r,d,H⟩ := g
  cases b
  · exact ⟨cleanDonor h.col single free target,⟨h.row,keep h.col⟩⟩
  exact ⟨cleanDonor h.row single free target,⟨keep h.row,h.col⟩⟩

theorem ClaimOwners.continue {q : Book} {rules : Rules} {bs : List Batch}
    (h : ClaimOwners q rules) (single : Single rules)
    (rulesOK : ∀ b∈bs,Free rules b.d ∧ PortOwnership.Claims rules b.d b.body) :
    Separate q (bs.map (opcode F)) ∧
      ClaimOwners ((bs.map (opcode F)).foldl record q) rules := by
  induction bs generalizing q with
  | nil => exact ⟨True.intro,h⟩
  | cons b bs ih =>
    obtain ⟨ok,after⟩ := h.add single b (rulesOK _ List.mem_cons_self).1 (rulesOK _ List.mem_cons_self).2
    obtain ⟨valid,endp⟩ := ih after (fun _ m=>rulesOK _ (List.mem_cons_of_mem _ m))
    exact ⟨⟨ok,valid⟩,endp⟩

theorem appendLayout {q : Book} {old new : List (Op F)}
    (a : Separate q old) (b : Separate (old.foldl record q) new) :
    Separate q (old++new) := by
  induction old generalizing q with
  | nil => exact b
  | cons o os ih => exact ⟨a.1,ih a.2 b⟩

#print axioms ClaimOwners.continue
#print axioms appendLayout
end PortCue
