import LocalQueue
import BoardFirst
import BoardRead
/-! Unconditional first-direct branch from the actual proposal's normalized
arrays through every local rebuild. The exposed chart is computed by a
finite recursion on the changed gate list and carries no pending queue. -/
namespace BoardQueue
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision ParityPad ParityPrice
  ParityInvariant ForestLine.Executable BoardOrigin BoardScope RebuildGeometry
  RebuildLive RebuildMachine RebuildRep RebuildSupport SinglePortState BoardRead
  ParityGrowthSolve LocalOne

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  {a : Proposal F (Lex P)} {t : ParityInit.Table Nat F} {z : Result P}

def initial (h : Concrete u sc a) := board (shape (admitted h))

theorem queued (h : Concrete u sc a) (sparse : Sparse (initial h)) :
    Ready (initial h) a.new := by
  obtain ⟨_,v,_,_,_,_,known,_,_,num⟩ := loaded h
  exact ⟨v,num,sparse,(List.nodup_append.mp (shape (admitted h)).1).2.1,known⟩

def complete (h : Concrete u sc a) (sparse : Sparse (initial h)) :=
  drain (scalars sc) a.new (queued h sparse) (loaded h).2.2.2.1 (loaded h).2.2.2.2.1

theorem cleared (h : Concrete u sc a) (sparse : Sparse (initial h)) :
    let b := initial h
    let t := complete h sparse
    BoardRead.read u a = some b ∧ Basis (matrix u) u.rows a.B' ∧
    t.chart.w.G = lines u ∧ Active t.chart [] ∧ Sparse t.chart ∧
    BT1 t.chart (matrix u) u.rows a.B' a.N' t.table ∧ Axis t.chart a.B' a.N' ∧
    Transfer b t.chart t.rename ∧
    (∀ e ∈ lines u, (drop P).map (ParityInvariantPrice.amount a.B' t.chart.p.a e) =
      ParityInvariantPrice.target u sc e) := by
  let t := complete h sparse
  obtain ⟨r,_,bas,_,_,prices,_⟩ := loaded h
  refine ⟨r,bas,t.transfer.real,t.cleared.active,t.cleared.sparse,t.rep,t.axis,t.transfer,?_⟩
  intro e m
  have p := t.transfer.prices e.1 (ParityTight.ends_iff.mpr ⟨_,m,.inl rfl⟩)
  have q := t.transfer.prices e.2 (ParityTight.ends_iff.mpr ⟨_,m,.inr rfl⟩)
  have eq : ParityInvariantPrice.amount a.B' t.chart.p.a e =
      ParityInvariantPrice.amount a.B' (initial h).p.a e := by
    unfold ParityInvariantPrice.amount ParityPivotDual.col
    rw [p,q]
  exact (congrArg (drop P).map eq).trans (prices _ m)

theorem directShape (h : Concrete u sc (firstBoard u t z)) : Sparse (initial h) := by
  have real (j : Nat) (i : Nat) (m : i ∈ ends (initial h).w.G)
      (v : (initial h).w.S j i = true) : i/2 = j := by
    change ParityGrowthWide.S u j i = true at v
    rw [ParityGrowthWide.original u _ m] at v
    exact of_decide_eq_true v
  refine ⟨(loaded h).2.2.2.2.2.2.2.1,?_,?_⟩
  · intro j _ i m r x n a
    have p := real j i m r
    have q := real j x n a
    unfold LocalDiscover.other
    split <;> omega
  intro j _ k _ i m p q
  exact (real j i m p).symm.trans (real k i m q)

variable [LT P] [Std.LawfulOrderLT P]

def direct (e : ParityEncounter.Pending u sc t z) (diff : ¬ParityRaw.common u z) :=
  complete (BoardFirst.concrete e diff) (directShape _)

theorem first (e : ParityEncounter.Pending u sc t z) (diff : ¬ParityRaw.common u z) :
    let a := firstBoard u t z
    let b := initial (BoardFirst.concrete e diff)
    let o := direct e diff
    BoardRead.read u a = some b ∧ Basis (matrix u) u.rows a.B' ∧
    o.chart.w.G = lines u ∧ Active o.chart [] ∧ Sparse o.chart ∧
    BT1 o.chart (matrix u) u.rows a.B' a.N' o.table ∧ Axis o.chart a.B' a.N' ∧
    Transfer b o.chart o.rename ∧
    (∀ e ∈ lines u, (drop P).map (ParityInvariantPrice.amount a.B' o.chart.p.a e) =
      ParityInvariantPrice.target u sc e) :=
  cleared (BoardFirst.concrete e diff) (directShape _)

#print axioms queued
#print axioms cleared
#print axioms directShape
#print axioms first

end BoardQueue
