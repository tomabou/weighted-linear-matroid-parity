import SinglePortInterior

/-!
# One physical output table for the first local witnesses
No old Interior, request for the pivot, alternate chart, output mask,
regularity or post-price hypothesis is an input. In particular, a table
cannot be re-selected separately for different endpoints or parents.
-/
namespace SinglePortReady
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision
  ParityInvariantRequest ParityPeelPass ParityInvariantWitness ParitySource
  ParityInvariantPost ParityInvariantPrice ParityInvariantCuts ParityUnperturb
  ParityInvariantCarry ParityProgressShape ParityDefect
  SinglePortOldSlots SinglePortLines SinglePortInterior
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat} {J : Nat} {L X Y : List Nat}
  {v : Endpt (Line z J)} {M : Nat → Nat → F} {h : Nat → Q}

theorem realMask (a : Prior z g) :
    mask (padded g v L) ∘ orig =
      standard (path z J) (fun _ => mask L ∘ orig) v := by
  funext x
  have out : orig x ∉ ends (ParityGateSum.wires (fill z g J L)) :=
    fun mem => noRealDummy z (real x) ((omitted (J:=J) (L:=L) a).2 mem)
  have e : (orig x = chosen v) ↔ x = anchor (path z J) v :=
    ⟨fun e => inject e,fun e => congrArg orig e⟩
  by_cases eq : x = anchor (path z J) v
  · subst x; simp [mask,standard,padded,out,core_mem,chosen]
  simp [mask,standard,padded,out,core_mem,e,eq]

theorem formula (a : Prior z g) (r : Route z g J v L) (n : Normal z J)
    (ap : AP1 B (z.R++z.Z) (lines u)) :
    Formula (mask (pivot z) ∘ orig) v (mask (padded g v L) ∘ orig) := by
  rw [realMask a]
  exact .ordinary (fun _ => mask L ∘ orig) (allFull n ap) r.whole (decide_eq_true r.used)

theorem fullReal {V₀ V₁ : List Nat} (w : Witness z M h J V₀ V₁ X Y)
    (hj : J ∈ z.new) (c : Shape z)
    (otherEnd : orig (other v) ∈ X++Y)
    (whole : ∀ j, j ≠ v.1 → full (mask (X++Y) ∘ orig) j) :
    ∀ e ∈ lines u, e.1 ∈ orig v :: (X++Y) ↔ e.2 ∈ orig v :: (X++Y) := by
  intro e he
  by_cases cover : z.dual.S J e.1 = true
  · let i : Line z J := ⟨e,he,cover⟩
    change orig (i,true) ∈ orig v :: (X++Y) ↔ orig (i,false) ∈ orig v :: (X++Y)
    by_cases same : i = v.1
    · rw [same]
      rcases v with ⟨a,b⟩
      cases b <;> simp only [other,Bool.not_true,Bool.not_false] at otherEnd ⊢ <;>
        simp [otherEnd]
    have left : orig (i,true) ≠ orig v := fun e => same (congrArg Prod.fst (inject e))
    have right : orig (i,false) ≠ orig v := fun e => same (congrArg Prod.fst (inject e))
    have both := whole i same
    simp only [List.mem_cons,left,right,false_or]
    simpa only [full,Function.comp_apply,mask,decide_eq_decide] using both
  · have same := ParityInvariantCuts.whole (c.cut _ ((z.slots.select _).mp hj).1) he
    have on (x) (hx : x ∈ orig v :: (X++Y)) : z.dual.S J x = true := by
      rcases List.mem_cons.mp hx with rfl|inList
      · exact internal c hj v
      exact (w.live _ inList).1
    exact ⟨fun m => False.elim (cover (on _ m)),fun m => False.elim (cover (same.trans (on _ m)))⟩

/-- The concrete post-exchange witness with the global gap equality. -/
structure Ready (z : Collision u B B' Q) (M : Nat → Nat → F) (h : Nat → Q)
    (J : Nat) (v : Endpt (Line z J)) (X Y : List Nat) : Prop where
  row : X ⊆ rows z
  col : Y ⊆ cols z
  live : ∀ i ∈ X++Y, z.dual.S J i = true ∧ i ∉ deleted z
  slots : ∀ p ∈ gates z,
    (p.row ∈ X ↔ z.dual.S J p.row = true) ∧ (p.col ∈ Y ↔ z.dual.S J p.col = true)
  self : tip (active z J) ∈ X++Y ∧ ParityShieldPort.bud (active z J) ∉ X++Y
  omitEnd : orig v ∉ X++Y
  mate : orig (other v) ∈ X++Y
  fullPairs : ∀ e ∈ lines u, e.1 ∈ orig v :: (X++Y) ↔ e.2 ∈ orig v :: (X++Y)
  regular : ParityConnectJoin.Regular M X Y
  determinant : ParityOptimal.minor M X Y ≠ 0
  balanced : gap z.dual.S z.dual.cs (post z h) z.dual.q (X++Y) = 0

theorem construct (a : Prior z g) (r : Route z g J v L) (n : Normal z J)
    (hj : J ∈ z.new) (c : Shape z) (ap : AP1 B (z.R++z.Z) (lines u))
    (w : All z M h) : ∃ X Y, Ready z M h J v X Y := by
  obtain ⟨V₀,V₁,perm,b⟩ := SinglePortInterior.build r a hj
  obtain ⟨X,Y,out⟩ := w _ _ _ b
  have e : mask (V₀++V₁) = mask (padded g v L) := by
    funext i
    simp only [mask,perm.mem_iff]
  have f := formula a r n ap
  rw [←e] at f
  obtain ⟨off,mate,closed⟩ := out.real _ orig v (internal c hj) f
  exact ⟨X,Y,out.row,out.col,out.live,out.slots,out.self (List.mem_append_right _ hj),
    off,mate,fullReal out hj c mate closed,out.regular,out.determinant,out.balanced⟩

variable [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder Q]
  [Std.LawfulOrderLT Q] [OrderedAdd Q] {sc : Scalars P} {π : Forget Q P}

/-- Same Follow and hence same repaired matrix, simultaneously for every
waiting parent, every real endpoint and every valid pre-exchange route.
These hypotheses refer only to the old step or to the successful scan. -/
theorem simultaneous (tr : ParityInvariant.Trace u sc π z)
    (base : Basis (ParityPad.matrix u) u.rows B) (a : Prior z g)
    (sourceFree : ∀ J ∈ z.new, Normal z J)
    (routes : ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ L, Route z g J v L) :
    ∃ w : Follow u sc π z, ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ X Y,
      Ready z (ParityInvariantNext.table w.toFollow) w.h J v X Y := by
  obtain ⟨w⟩ := ParityInvariantCarry.next tr base
  refine ⟨w,?_⟩
  intro J hj v
  obtain ⟨L,r⟩ := routes J hj v
  exact construct a r (sourceFree _ hj) hj tr.cuts (ParityCollision.update z base).2.1 w.automatic

#print axioms realMask
#print axioms formula
#print axioms fullReal
#print axioms construct
#print axioms simultaneous
end SinglePortReady
