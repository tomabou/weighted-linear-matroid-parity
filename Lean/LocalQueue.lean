import LocalOneTransport
/-! Finite postorder driver, for a queue of disjoint one-line parents. The recursion decreases on the actual list of touched gates; neither a collision nor an endpoint proof is an input. -/
namespace LocalOne
open LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  {x y : Nat} {w : World}

  {b : State F P} {f : Nat → Nat} {B N : List Nat} {j k : Nat}

structure Sparse (s : State F P) : Prop where
  positive : ∀ j ∈ s.w.keys, 0 < s.p.q j
  one : ∀ j ∈ s.w.keys,
    ∀ i ∈ ends s.w.G, s.w.S j i = true → ∀ x ∈ ends s.w.G, s.w.S j x = true →
      x = i ∨ x = other i
  apart : ∀ j ∈ s.w.keys, ∀ k ∈ s.w.keys, ∀ i ∈ ends s.w.G,
    s.w.S j i = true → s.w.S k i = true → j = k

omit [Field F] [LE P] in
theorem Sparse.preserved (h : Sparse s) (t : Transfer s b f) : Sparse b := by
  constructor
  · intro j mj
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp (t.active.mem_iff.mpr mj)
    rw [t.oldPrice j (s.keys m)]
    exact h.positive _ m
  · intro j mj i r a x u z
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp (t.active.mem_iff.mpr mj)
    rw [t.real] at r u
    rw [t.mask _ (s.keys m) (.inl m) i r] at a
    rw [t.mask _ (s.keys m) (.inl m) x u] at z
    exact h.one _ m _ r a _ u z
  intro j mj k nk i r a z
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp (t.active.mem_iff.mpr mj)
  obtain ⟨k,n,rfl⟩ := List.mem_map.mp (t.active.mem_iff.mpr nk)
  rw [t.real] at r
  rw [t.mask _ (s.keys m) (.inl m) i r] at a
  rw [t.mask _ (s.keys n) (.inl n) i r] at z
  exact congrArg f (h.apart _ m _ n _ r a z)

omit [Field F] [LE P] in
theorem Sparse.lonely (h : Sparse s) (v : InhabitedKeys s.w) (m : j ∈ s.w.keys) :
    Lonely s.w j := by
  refine ⟨h.one _ m,?_⟩
  intro k n ne low
  obtain ⟨i,r,a⟩ := v _ n
  exact ne (h.apart _ n _ m _ r a (low _ a))

structure Ready (s : State F P) (rs : List Nat) : Prop where
  active : Active s rs
  numbered : Numbered s.w
  sparse : Sparse s
  nd : rs.Nodup
  covers : ∀ J ∈ rs, Known s J

theorem work (q : Ready s (H::rs)) : Work s (H::rs) H empty := by
  have h := (q.active.pending H List.mem_cons_self).1
  refine ⟨q.active,q.numbered,List.mem_cons_self,?_,q.sparse.positive _ h,initial _ _⟩
  intro J m
  have n := (q.active.pending J m).1
  rcases laminar q.active.toHealthy _ h _ n with low|high|apart
  · exact .inl low
  · obtain ⟨i,r,a⟩ := q.active.occupied _ n
    have eq := q.sparse.apart _ n _ h _ r a (high _ a)
    subst J
    exact .inl high
  exact .inr apart

theorem solo (q : Ready s (H::rs)) : Lonely s.w H :=
  q.sparse.lonely q.active.occupied (layer (work q)).root

variable [DecidableEq F] [DecidableEq P] [DecidableLE P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] (sc : Scalars P)
  {T : Type} {A : T → Nat → F} {rows : List T} {K : Nat → Nat → F}

def step (q : Ready s (H::rs)) := merge (work q) (solo q) (q.covers H List.mem_cons_self)

theorem next (q : Ready s (H::rs)) (rep : BT1 s A rows B N K) (a : Axis s B N) :
    let e := step q
    let p := settle e sc (wraps (work q) (solo q) _) rep.1 a q.nd
    let s' := finish e sc
    Ready s' rs ∧ BT1 s' A rows B N (coeff p (coefficients e K)) ∧
    Axis s' B N ∧ Transfer s s' (flipAt s H) := by
  have w : Wrapped (step q) := wraps (work q) (solo q) _
  have tr := transport sc (step q) w rep.1 a q.nd rep q.covers
  obtain ⟨v,r,l,_,g⟩ := settlement (step q) sc w rep.1 a q.nd rep q.covers
  rw [List.erase_cons_head] at v g
  exact ⟨⟨v,q.numbered,q.sparse.preserved tr,(List.nodup_cons.mp q.nd).2,g⟩,r,l,tr⟩

structure Output (s : State F P) (A : T → Nat → F) (rows : List T) (B N : List Nat) where
  chart : State F P
  table : Nat → Nat → F
  rename : Nat → Nat
  cleared : Ready chart []
  rep : BT1 chart A rows B N table
  axis : Axis chart B N
  transfer : Transfer s chart rename

def drain (rs : List Nat) {s : State F P} {K : Nat → Nat → F}
    (q : Ready s rs) (rep : BT1 s A rows B N K) (a : Axis s B N) :
    Output s A rows B N := by
  cases rs with
  | nil => exact ⟨s,K,_root_.id,q,rep,a,Transfer.id s⟩
  | cons H rs =>
    let h := next sc q rep a
    let t := drain rs h.1 h.2.1 h.2.2.1
    exact ⟨t.chart,t.table,t.rename ∘ flipAt s H,t.cleared,t.rep,t.axis,
      Transfer.trans h.2.2.2 t.transfer⟩
termination_by rs

#print axioms Sparse.preserved
#print axioms Sparse.lonely
#print axioms work
#print axioms solo
#print axioms next

end LocalOne
