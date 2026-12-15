import RebuildRep
import RebuildProgram
/-! Preserve the real/dummy row and column assignment under every
computed operation, alongside the chart representation. -/
namespace RebuildSupport
open Lean.Grind ParityBud ParityBridge ParityLayout ParityCode RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildGraft RebuildBorderShape RebuildHistory RebuildRep
  RebuildGraftDual RebuildBirth RebuildDropDual RebuildRetire RebuildMachine RebuildProgram

variable {F P : Type} [Field F] {s b : State F P} {B N : List Nat} {k i j : Nat}

def Pair (s : State F P) (B N : List Nat) (i j : Nat) :=
  i ∈ B ++ D s.w ∧ j ∈ N ++ E s.w
def Axis (s : State F P) (B N : List Nat) := ∀ i j, s.M i j ≠ 0 → Pair s B N i j

omit [Field F] in
theorem grow (a : Ext s b k) (p : Pair s B N i j) : Pair b B N i j := by
  obtain ⟨r,c⟩ := order a
  exact ⟨(List.mem_append.mp p.1).elim (List.mem_append_left _)
    (fun m => List.mem_append_right _ (r.mem_iff.mpr (List.mem_cons_of_mem _ m))),
    (List.mem_append.mp p.2).elim (List.mem_append_left _)
    (fun m => List.mem_append_right _ (c.mem_iff.mpr (List.mem_cons_of_mem _ m)))⟩

omit [Field F] in
theorem shrink (a : Ext s b k) (p : Pair b B N i j) (hi : i ∈ s.w.panel)
    (hj : j ∈ s.w.panel) : Pair s B N i j := by
  obtain ⟨r,c⟩ := order a
  exact ⟨(List.mem_append.mp p.1).elim (List.mem_append_left _)
    (fun m => List.mem_append_right _ ((List.mem_cons.mp (r.mem_iff.mp m)).resolve_left
      (oldAway a hi).1)),
    (List.mem_append.mp p.2).elim (List.mem_append_left _)
    (fun m => List.mem_append_right _ ((List.mem_cons.mp (c.mem_iff.mp m)).resolve_left
      (oldAway a hj).2))⟩

theorem graftAxis (h : Axis s B N) (k r : Nat) : Axis (graft s k r) B N := by
  intro i j nz
  by_cases e : (graft s k r).M i j = s.M i j
  · exact h _ _ (e ▸ nz)
  simp only [graft] at e
  split at e
  · rw [repair] at e
    split at e
    · obtain ⟨l,m⟩ := changed e
      exact ⟨(h _ _ l).1,(h _ _ m).2⟩
    exact False.elim (e rfl)
  change repair (ParityProjection.turn s.M) r (bud s.w k) (s.w.S k) j i ≠
    ParityProjection.turn s.M j i at e
  rw [repair] at e
  split at e
  · obtain ⟨l,m⟩ := changed e
    exact ⟨(h _ _ m).1,(h _ _ l).2⟩
  exact False.elim (e rfl)

theorem dropAxis (h : Axis s B N) (hk : k ∈ s.w.keys) : Axis (retired s k hk) B N := by
  intro i j nz
  obtain ⟨hi,hj⟩ := supported hk i j nz
  apply shrink (RebuildRetire.ext hk) _ hi hj
  by_cases same : (retired s k hk).M i j = s.M i j
  · exact h _ _ (same ▸ nz)
  change (if i ∈ shorter s.w k ∧ j ∈ shorter s.w k then
    schur s.M (R s k) (C s k) i j else 0) ≠ s.M i j at same
  rw [ite_eq_left (show i ∈ shorter s.w k ∧ j ∈ shorter s.w k from ⟨hi,hj⟩)] at same
  obtain ⟨l,m⟩ := changed same
  exact ⟨(h _ _ l).1,(h _ _ m).2⟩

variable [IntModule P]

theorem birthAxis (h : Axis s B N) (seed : Seed s k) (r g : Nat) :
    Axis (born seed r g) B N := by
  let b := born seed r g
  let a := RebuildBirth.ext seed r g
  have p : Pair b B N (R s k) (C s k) :=
    ⟨List.mem_append_right _ ((order a).1.mem_iff.mpr List.mem_cons_self),
      List.mem_append_right _ ((order a).2.mem_iff.mpr List.mem_cons_self)⟩
  have old : ∀ i j, s.M i j ≠ 0 → Pair b B N i j :=
    fun _ _ e => grow a (h _ _ e)
  intro i j nz
  change createMatrix s k r g i j ≠ 0 at nz
  unfold createMatrix at nz
  cases orient : s.w.S k (R s k)
  · rw [orient,Bool.not_false,ParityInsert.transpose] at nz
    exact RebuildBirthDual.lift (A:=ParityProjection.turn s.M) (fun x y => Pair b B N y x)
      (fun _ _ e => old _ _ e) p
      (fun _ _ e => ⟨(old _ _ e).1,p.2⟩)
      (fun _ _ e => ⟨p.1,(old _ _ e).2⟩)
      (fun _ _ _ _ l m => ⟨(old _ _ m).1,(old _ _ l).2⟩) nz
  rw [orient,Bool.not_true] at nz
  exact RebuildBirthDual.lift (A:=s.M) (Pair b B N) old p
    (fun _ _ e => ⟨p.1,(old _ _ e).2⟩)
    (fun _ _ e => ⟨(old _ _ e).1,p.2⟩)
    (fun _ _ _ _ l m => ⟨(old _ _ l).1,(old _ _ m).2⟩) nz

variable [LE P] [LT P] [DecidableEq F] [DecidableEq P] [DecidableLE P]
  {sc : Scalars P} {rs : List Nat}

theorem instruction (h : Axis s B N) (c : Cmd s rs) : Axis (c.perform sc) B N := by
  cases c with
  | graft => exact graftAxis h _ _
  | birth => exact birthAxis h _ _ _
  | retire => exact dropAxis h _
  | pay => exact h

theorem finalAxis (p : Program sc s rs) (h : Axis s B N) : Axis p.finish B N := by
  induction p with
  | done => exact h
  | cons c _ _ ih => exact ih (instruction h c)

def coeff : {s : State F P} → {rs : List Nat} → Program sc s rs →
    (Nat → Nat → F) → Nat → Nat → F
  | _,_,.done _ _,K => K
  | s,_,.cons c _ p,K => coeff p (adjust K s (c.perform sc) (c.op sc))

variable [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {X : Type} {A : X → Nat → F} {rows : List X} {K : Nat → Nat → F}

theorem finalRep (p : Program sc s rs) (h : Active s rs) (b : BT1 s A rows B N K) :
    BT1 p.finish A rows B N (coeff p K) := by
  induction p generalizing K with
  | done => exact b
  | cons c order _ ih =>
    obtain ⟨a,e⟩ := advanceOne sc h c order
    exact ih a (RebuildRep.step b e)

#print axioms grow
#print axioms shrink
#print axioms graftAxis
#print axioms dropAxis
#print axioms birthAxis
#print axioms instruction
#print axioms finalAxis
#print axioms finalRep

end RebuildSupport
