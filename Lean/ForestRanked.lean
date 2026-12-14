import ForestChart
import ForestNoRescan

/-!
Every chronologically reached frontier has an acyclic set of genuine
physical parent contacts. Contracted depth is zero at a source and
one greater than the external parent's old depth otherwise. Later
discoveries may use any valid order; each inserts one previously
unoccupied line immediately deeper than the chosen live sender.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable
variable {F P : Type} {u : Input F P}

theorem realId {k : Nat} (hk : k ∈ ids u) : k ≠ slot u :=
  Nat.ne_of_lt (List.mem_range.mp hk)

variable
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g i : Nat}
  {c : Choice} {s : Pulse P}

theorem outsideBlock (h : Readout c q) (hx : x/2 ∈ ids u)
    (ex : ¬q.lines (x/2)) : c.blockAt u x = x/2 := by
  unfold Choice.blockAt
  apply ite_eq_right
  intro f
  have bad := ((h.group _).mp f).resolve_left ex
  exact bad.2.elim (fresh hx).1 (fresh hx).2

theorem insideBlock (h : Readout c q) (inc : q.lines (x/2)) :
    c.blockAt u x = slot u := ite_eq_left ((h.group _).mpr (.inl inc))

theorem twice (g : Nat) : mate (mate g) = g := by
  have := partner g
  have := partner (mate g)
  omega

structure Ranked (q : Post w) (c : Choice) (s : Pulse P) (D : Nat → Nat) : Prop where
  center : ∀ i, c.parent = some i → i∈s.R ∧ D (c.blockAt u i) < D (slot u)
  ordinary : ∀ x, x∈s.R → ¬q.lines (x/2) → source t.B (x/2) = false →
    ∃ i, q.Anchor s i (mate x) ∧ D (c.blockAt u i) < D (x/2)

def baseDepth (q : Post w) (k : Nat) :=
  if k = slot u then ForestChain.level (old w) q.parent else ForestPlain.level z.forest k

theorem lower (h : Readout c q) (hx : x/2 ∈ ids u) :
    q.baseDepth (c.blockAt u x) ≤ ForestPlain.level z.forest (x/2) := by
  by_cases inc : q.lines (x/2)
  · rw [insideBlock h inc,baseDepth,ite_eq_left rfl]
    exact q.edit.top _ inc
  rw [outsideBlock h hx inc,baseDepth,ite_eq_right (realId hx)]
  exact Nat.le_refl _

theorem rankedStart (pend : ParityEncounter.Pending u sc t z) (even : u.m%2=0)
    (h : Readout c q) : q.Ranked c (Executable.start u t z c) q.baseDepth := by
  have r := (startRoles pend h).1
  constructor
  · intro i hi
    rw [h.parent] at hi
    obtain ⟨a,pa,rfl⟩ := Option.map_eq_some_iff.mp hi
    refine ⟨(r _).mpr (.inr a.property),?_⟩
    have le := lower h ((plus u t.B z.h z.forest (axis a)).mp a.property).1
    rw [show q.baseDepth (slot u) = ForestChain.level (old w) q.parent by
      rw [baseDepth,ite_eq_left rfl],pa,ForestChain.level]
    exact Nat.lt_succ_of_le le
  intro x sx ex ns
  have old := ((r _).mp sx).resolve_left (fun live => ex ((q.exactLive _).mp live).1)
  have m := ((plus u t.B z.h z.forest x).mp old).2.resolve_left (by rw [ns]; decide)
  obtain ⟨i,pi⟩ := Option.ne_none_iff_exists'.mp m.1
  obtain ⟨mem,_,g,_,si,lt⟩ := w.law.ok _ _ pi
  have gate : z.forest.gate (x/2) = mate x := by
    have := m.2; have := partner x
    omega
  refine ⟨i,gate ▸ parentFrom pend even h pi ex,?_⟩
  apply Nat.lt_of_le_of_lt (lower h ((plus u t.B z.h z.forest i).mp si).1)
  rw [baseDepth,ite_eq_right (realId mem),ForestPlain.level,ForestPlain.level,ite_eq_right m.1]
  split <;> omega

#print axioms realId
#print axioms outsideBlock
#print axioms insideBlock
#print axioms twice
#print axioms lower
#print axioms rankedStart

namespace Ranked
variable {D : Nat → Nat} (r : q.Ranked c s D)
include r

theorem moved {δ : Lex P} : q.Ranked c (q.increase s δ) D := by
  refine ⟨r.center,?_⟩
  intro x sx ex ns
  obtain ⟨i,a,b⟩ := r.ordinary x sx ex ns
  exact ⟨i,a.increased,b⟩

theorem grow (m : q.Market s) (hit : q.Hit s i g) (hg : g/2 ∈ s.L) :
    ∃ D', q.Ranked c (Executable.attach s g) D' := by
  let D' := fun k => if k = g/2 then D (c.blockAt u i)+1 else D k
  obtain ⟨real,_⟩ := m.pattern.idle _ hg
  have same (y : Nat) (hy : y∈s.R) : D' (c.blockAt u y) = D (c.blockAt u y) := by
    apply ite_eq_right
    rw [Choice.blockAt]
    split
    · exact (realId real).symm
    exact fun e => (m.pattern.axes _ hy).2 (e.symm ▸ hg)
  refine ⟨D',?_,?_⟩
  · intro j hj
    obtain ⟨a,b⟩ := r.center j hj
    refine ⟨List.mem_cons_of_mem _ a,?_⟩
    rw [same _ a,show D' (slot u) = D (slot u) from ite_eq_right (realId real).symm]
    exact b
  intro y sy ex ns
  rcases List.mem_cons.mp sy with rfl | sy
  · refine ⟨i,?_,?_⟩
    · rw [twice]
      exact anchor m hit hg
    rw [same _ hit.live,(partner g).1]
    change _ < if g/2 = g/2 then _ else _
    rw [ite_eq_left rfl]
    exact Nat.lt_succ_self _
  obtain ⟨j,a,b⟩ := r.ordinary y sy ex ns
  have ne : y/2 ≠ g/2 := fun eq => (m.pattern.axes _ sy).2 (eq.symm ▸ hg)
  refine ⟨j,a.later hg,?_⟩
  rw [same _ a.parent,show D' (y/2) = D (y/2) from ite_eq_right ne]
  exact b
#print axioms moved
#print axioms grow

end Ranked

theorem Chronicle.ranked (ch : q.Chronicle c s)
    (pend : ParityEncounter.Pending u sc t z) (even : u.m%2=0) :
    ∃ D, q.Ranked c s D := by
  induction ch with
  | seed _ h => exact ⟨_,rankedStart pend even h⟩
  | dial _ _ ih =>
    obtain ⟨_,r⟩ := ih
    exact ⟨_,r.moved⟩
  | attach prev hit hg ih =>
    obtain ⟨_,r⟩ := ih
    exact r.grow prev.market hit hg

#print axioms Chronicle.ranked

end ForestLine.Post
