import LocalSplice
/-! Reflecting the forest labels after a birth. A new direct child is
positive, its own bud is negative, surviving direct children inherit
their node labels, and no bare line that moved inside keeps a bare label. -/
namespace LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J i j k x : Nat} {rs : List Nat} {d : Scores}
  (e : Entrance s rs H d)

def reflect : Scores :=
  ⟨fun i => if i ∈ ends s.w.G ∧ portion e i = false then d.a i else 0,
   fun j => if j = key s then 1 else d.σ j⟩

variable [DecidableEq F] [DecidableEq P]
theorem inherited (m : j ∈ s.w.keys) : j ∈ (result e).w.keys :=
  List.mem_cons_of_mem _ m

theorem childBelow : Below (result e).w.S (key s) H :=
  belowParent (layer e.work) (full e)

omit [Field F] [IntModule P] [LE P] [LT P] [DecidableEq F] [DecidableEq P] in
theorem childNe (m : j ∈ s.w.keys) : key s ≠ j :=
  fun eq => unused s (eq.symm ▸ s.keys m)

theorem oldLow (m : j ∈ s.w.keys) (n : k ∈ s.w.keys) :
    Below (result e).w.S j k ↔ Below s.w.S j k :=
  oldBelow (s.keys m) (s.keys n) (.inl m) (.inl n)

theorem oldMask (m : j ∈ s.w.keys) (r : x ∈ s.w.panel) :
    (result e).w.S j x = s.w.S j x := old m r

theorem belowOnly (m : j ∈ s.w.keys) (h : Below (result e).w.S (key s) j) :
    Below s.w.S H j := by
  apply (RebuildChildren.test (layer e.work).lam (layer e.work).root m).mp
  have fixed (x) (p : (result e).w.S (key s) x = true)
      (q : project s H x = tip s.w H) : s.w.S j (tip s.w H) = true := by
    have t : cuts s H (portion e) (up e) j x = true := h x p
    rw [existing (s.keys m) (.inl m),q] at t
    exact t
  cases hu : up e
  · have t : (base e).w.S (key s) (col s) = true := by
      rw [base,LocalReserve.fresh,maskCol,hu]; rfl
    exact fixed _ t (projectCol s H)
  have t : (base e).w.S (key s) (row s) = true := by
    rw [base,LocalReserve.fresh,maskRow,hu]
  exact fixed _ t (projectRow s H)

variable [DecidableLE P] (sc : Scalars P)
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

include sc in
theorem freshChild : key s ∈ children (result e).w H := by
  have l := layer (ready e sc)
  have root := (layer e.work).root
  apply (child_iff l.lam l.root).mpr
  refine ⟨(lower l.lam l.root).mpr ⟨List.mem_cons_self,childNe root,childBelow e⟩,?_⟩
  intro j m low
  obtain ⟨m,ne,p⟩ := (lower l.lam l.root).mp m
  rcases List.mem_cons.mp m with rfl|old
  · rfl
  change j ∈ s.w.keys at old
  exact False.elim (ne (anti old root ((oldLow e old root).mp p) (belowOnly e old low)))

include sc in
theorem carry : Marked (result e).w H (reflect e) := by
  have l := layer (ready e sc)
  have was := layer e.work
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro a m
    change a ∈ s.w.G at m
    have r : a.1 ∈ ends s.w.G := ParityTight.ends_iff.mpr ⟨_,m,.inl rfl⟩
    have t : a.2 ∈ ends s.w.G := ParityTight.ends_iff.mpr ⟨_,m,.inr rfl⟩
    simp only [reflect,r,t,(full e).whole _ m,true_and]
    split
    · exact e.work.scores.bare.line _ m
    rfl
  · intro j m i sl
    have no : i ∉ ends s.w.G := fun h => away (w:=(result e).w) h m sl rfl
    simp [reflect,no]
  · intro j m i _ t
    change (if i ∈ ends s.w.G ∧ portion e i = false then d.a i else 0) = 0
    split
    · rename_i p
      have live : i ∈ s.w.panel := List.mem_append_left _ p.1
      have known := l.known m
      rcases List.mem_cons.mp known with rfl|old
      · exact False.elim (Bool.false_ne_true (p.2.symm.trans ((oldAt e live).symm.trans t)))
      obtain ⟨ne,low⟩ := l.proper _ m
      obtain ⟨k,hk,sub⟩ := was.shadow _ old ne ((oldLow e old was.root).mp low)
      exact e.work.scores.bare.child _ hk i live (sub i ((oldMask e old live).symm.trans t))
    rfl
  · intro i
    simp only [reflect]
    split
    · exact e.work.scores.element i
    exact ⟨by decide,by decide⟩
  intro j
  simp only [reflect]
  split
  · exact ⟨by decide,by decide⟩
  exact e.work.scores.node j

include sc in
theorem resume : Work (result e) rs H (reflect e) :=
  labelled (ready e sc) (carry e sc)

include sc in
theorem orientation :
    (∀ i ∈ (result e).w.panel, (result e).w.S (key s) i = true →
      sign (result e).w H (reflect e) i = 1) ∧
    sign (result e).w H (reflect e) (bud (result e).w (key s)) = -1 := by
  have w := resume e sc
  have k := freshChild e sc
  constructor
  · intro i m h
    rw [sign,childRole (layer w) w.scores.bare _ k m h]
    simp [reflect]
  rw [signBud (layer w) w.scores k]
  simp [reflect]

#print axioms inherited
#print axioms childBelow
#print axioms childNe
#print axioms oldLow
#print axioms oldMask
#print axioms belowOnly
#print axioms freshChild
#print axioms carry
#print axioms resume
#print axioms orientation

end LocalSplice
