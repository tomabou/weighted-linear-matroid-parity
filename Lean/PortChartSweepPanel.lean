import PortChartSweepRun
import PortOwnerProject

/-! Only the legal row/column rectangle must agree with the logical table. The wrong orientation is never interpreted by a raw read. A strict shear realizes exactly one existing StencilGraft operation. -/
namespace PortChart.Exit.Sweeper
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store eval dense width)
open FiveStoreBudget (tick)
open StencilRelink (Buffer Frame)
open StencilShearLoop (Args fee cmd)
open RollCode (Tape)
open TensorBlocks (Table)
open PortOwnership (Owned)
open ForestLine.Executable (Desk Frontline Shelf)
open ForestLine (Touch)
open ParityProjection (perform turn)
variable {F P : Type} [Field F] {i j r d : Nat} {s z : Frontline F P}
  {a : Desk F P} {store post : Store F} {t : Table} {N b D : Nat} {x : Tape F}
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

def Match (a : Desk F P) (store : Store F) : Prop :=
  ∀ i∈a.shelf.rows, ∀ j∈a.shelf.cols, a.shelf.M i j=eval store i j

omit [Field F] in
theorem rowSide (o : a.Oriented)
    (m : i∈a.shelf.axes) (p : a.s.g.pos i=true) : i∈a.shelf.rows := by
  have : i∈a.shelf.rows ∨ i∈a.shelf.cols := List.mem_append.mp m
  exact this.resolve_right (fun b=>Bool.false_ne_true ((o.2 i b).symm.trans p))

omit [Field F] in
theorem colSide (o : a.Oriented)
    (m : i∈a.shelf.axes) (p : a.s.g.pos i=false) : i∈a.shelf.cols := by
  have : i∈a.shelf.rows ∨ i∈a.shelf.cols := List.mem_append.mp m
  exact this.resolve_left (fun b=>Bool.false_ne_true (p.symm.trans (o.1 i b)))

def probeAt (a : Desk F P) (store : Store F) (r i : Nat) : F :=
  if a.s.g.pos r=a.s.g.pos i then 0
  else if a.s.g.pos i then eval store i r else eval store r i

theorem probeRead (v : a.shelf.Sparse) (o : a.Oriented) (m : Match a store)
    (root : r∈a.shelf.axes) (target : i∈a.shelf.axes) :
    probeAt a store r i≠0 ↔ Touch a.shelf.M r i := by
  constructor
  · unfold probeAt
    split
    · intro bad;exact False.elim (bad rfl)
    rename_i opp
    cases p : a.s.g.pos i with
    | true =>
      have q : a.s.g.pos r=false := Bool.eq_false_iff.mpr (fun e=>opp (e.trans p.symm))
      rw [←m _ (rowSide o target p) _ (colSide o root q)]
      exact Or.inr
    | false =>
      have q : a.s.g.pos r=true := by cases h : a.s.g.pos r <;> grind only
      rw [←m _ (rowSide o root q) _ (colSide o target p)]
      exact Or.inl
  intro edge
  rcases edge with nz|nz
  · obtain ⟨x,y⟩ := v.2 r i nz
    simpa [probeAt,o.1 _ x,o.2 _ y,←m r x i y] using nz
  obtain ⟨x,y⟩ := v.2 i r nz
  simpa [probeAt,o.1 _ x,o.2 _ y,←m i x r y] using nz

def axisCol (s : Frontline F P) (i : Nat) := !(s.desk.s.g.pos (s.desk.s.entry i))
def shear (s : Frontline F P) (i r : Nat) :=
  StencilGraft.op F (axisCol s i) (s.desk.s.entry i) r [i]

theorem sign (a b c d : F) : a-b/c*d=a+(-b/c)*d := by
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv,Ring.neg_mul,Ring.neg_mul,
    AddCommGroup.sub_eq_add_neg]

theorem updated (v : s.desk.shelf.Sparse) (o : s.desk.Oriented)
    (m : Match s.desk store) (donor : Touch s.desk.shelf.M r (s.desk.s.entry i))
    (new : eval post=dense (eval store) (shear s i r)) :
    Match (erase s i r).desk post := by
  intro l row k col
  change l∈s.desk.shelf.rows at row
  change k∈s.desk.shelf.cols at col
  change perform s.desk.shelf.M (s.desk.clearOp i r) l k=_
  rw [new]
  rcases donor with nz|nz
  · obtain ⟨root,bud⟩ := v.2 _ _ nz
    have side := o.2 _ bud
    simp only [perform,Desk.clearOp,ParityGuard.create,side,Bool.false_eq_true,↓reduceIte,
      ParityProjection.col,shear,StencilGraft.op,axisCol,Bool.not_false,dense,
      FiveStore.colCoeff,List.mem_singleton]
    by_cases eq : k=i
    · subst k
      rw [ite_eq_left rfl,ite_eq_left rfl,m _ row _ col,m _ root _ col,m _ root _ bud,m _ row _ bud]
      exact sign _ _ _ _
    simp only [ite_eq_right eq,m _ row _ col,Semiring.zero_mul,AddCommMonoid.add_zero]
  obtain ⟨bud,root⟩ := v.2 _ _ nz
  have side := o.1 _ bud
  simp only [perform,Desk.clearOp,ParityGuard.create,side,↓reduceIte,
    ParityProjection.col,turn,shear,StencilGraft.op,axisCol,Bool.not_true,Bool.false_eq_true,dense,
    FiveStore.rowCoeff,List.mem_singleton]
  by_cases eq : l=i
  · subst l
    rw [ite_eq_left rfl,ite_eq_left rfl,m _ row _ col,m _ row _ root,m _ bud _ root,m _ bud _ col]
    exact sign _ _ _ _
  simp only [ite_eq_right eq,m _ row _ col,Semiring.zero_mul,AddCommMonoid.add_zero]

#print axioms probeRead
#print axioms updated
end PortChart.Exit.Sweeper
