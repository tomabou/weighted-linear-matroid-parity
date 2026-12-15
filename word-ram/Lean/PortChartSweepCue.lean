import PortChartSweepPanel

/-! The descriptor list for a whole sweep is fixed by labels. No intermediate matrix entries, touched/untouched bit, prices, or field decisions enter this list. A zero numerator simply installs a legal zero coefficient. -/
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

structure Cue where
  column : Bool
  donor : Nat
  stem : Nat
  target : Nat

def Cue.code (e : Cue) (F : Type) := StencilGraft.op F e.column e.donor e.stem [e.target]
def Cue.Legal (N : Nat) (e : Cue) := e.donor<N ∧ e.stem<N ∧ e.target<N

def card (s : Frontline F P) (i r : Nat) : Cue :=
  ⟨axisCol s i,s.desk.s.entry i,r,i⟩

def stage (s : Frontline F P) (i : Nat) : Option Nat :=
  match s.desk.s.prev (s.desk.s.g.block i) with
  | none => none
  | some r =>
    if s.desk.s.g.role i=.plus ∧ s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i) ∧
        s.desk.s.g.pos i=s.desk.s.g.pos (s.desk.s.entry i)
    then some r else none

def deck (s : Frontline F P) : List Nat → List Cue
  | [] => []
  | i::xs =>
    match stage s i with
    | none => deck s xs
    | some r => card s i r :: deck s xs

omit [Field F] in
theorem stageEq : stage s i=some r ↔
    Eligible s i r ∧ s.desk.s.g.pos i=s.desk.s.g.pos (s.desk.s.entry i) := by
  unfold stage Eligible
  cases h : s.desk.s.prev (s.desk.s.g.block i) with
  | none => simp
  | some j =>
    dsimp only
    split
    · simp only [Option.some.injEq];grind only
    simp only [reduceCtorEq,Option.some.injEq];grind only

omit [Field F] in
theorem deckSize (s : Frontline F P) (xs : List Nat) : (deck s xs).length≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [deck]
    cases stage s i <;> simp only [List.length_cons] <;> omega

omit [Field F] in
theorem deckEq (h : z.desk.s=s.desk.s) (k : z.mark=s.mark) (xs : List Nat) :
    deck z xs=deck s xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have same : stage z i=stage s i := by simp only [stage,h,k]
    have token : card z i=card s i := by funext j; simp only [card,axisCol,h]
    rw [deck,deck,same,ih]
    cases stage s i with
    | none => rfl
    | some j => exact congrArg (fun f=>f j::deck s xs) token

theorem inactive (q : Clean s i) (eligible : Eligible s i r) :
    (erase s i r).desk.shelf.M=s.desk.shelf.M := by
  have no := q r eligible
  have l : s.desk.shelf.M i r=0 := Classical.byContradiction (fun x=>no (.inr x))
  have m : s.desk.shelf.M r i=0 := Classical.byContradiction (fun x=>no (.inl x))
  change perform s.desk.shelf.M (s.desk.clearOp i r)=_
  funext j k
  unfold Desk.clearOp ParityGuard.create perform
  split <;> simp only [turn,ParityProjection.col,l,m,Field.div_eq_mul_inv,
    Semiring.zero_mul,AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero,
    AddCommMonoid.add_zero,ite_self]

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {u : Input F P} {w : Books P} {xs : List Nat}

omit [DecidableEq F] [DecidableLE P] in
theorem issued (p : s.desk.Eager i r) (v : s.desk.LiveState sc)
    (o : s.desk.Oriented) (key : s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i)) :
    stage s i=some r := by
  have edge := v.links _ _ p.plus p.parent
  refine stageEq.mpr ⟨⟨p.plus,p.parent,key⟩,?_⟩
  change Touch s.desk.shelf.M r (s.desk.s.entry i) at edge
  rcases edge with x|x <;> rcases p.hit with y|y
  · exact (o.2 _ (v.sparse.2 _ _ y).2).trans (o.2 _ (v.sparse.2 _ _ x).2).symm
  · exact False.elim (Bool.false_ne_true ((o.2 _ (v.sparse.2 _ _ y).2).symm.trans
      (o.1 _ (v.sparse.2 _ _ x).1)))
  · exact False.elim (Bool.false_ne_true ((o.2 _ (v.sparse.2 _ _ x).2).symm.trans
      (o.1 _ (v.sparse.2 _ _ y).1)))
  exact (o.1 _ (v.sparse.2 _ _ y).1).trans (o.1 _ (v.sparse.2 _ _ x).1).symm

theorem fire (h : Station sc u s w) (ready : stage s i=some r)
    (m : Match s.desk store) (owners : Owned store (owns s.desk s.mark)) :
    ∃ post,FiveStore.step store ((card s i r).code F)=some post ∧
      Owned post (owns s.desk s.mark) ∧ width post=width store ∧
      Match (erase s i r).desk post := by
  obtain ⟨⟨plus,pr,key⟩,_⟩ := stageEq.mp ready
  have v := h.armed.ready.live
  have o := h.armed.ready.side
  have edge : Touch s.desk.shelf.M r (s.desk.s.entry i) := v.links _ _ plus pr
  have ne : i≠s.desk.s.entry i := fun eq=>
    (v.book.parent _ _ plus pr).2.2.1 ((congrArg _ eq).symm.trans plus)
  have free := owns.anchored h.escrow.toNetwork key
  have claims : PortOwnership.Claims (owns s.desk s.mark) (s.desk.s.entry i) [i] := by
    intro k mk
    rw [List.mem_singleton.mp mk]
    exact ⟨ne,key⟩
  have nz : (if axisCol s i then eval store r (s.desk.s.entry i)
      else eval store (s.desk.s.entry i) r)≠0 := by
    rcases edge with x|x
    · obtain ⟨root,bud⟩ := v.sparse.2 _ _ x
      simpa [axisCol,o.2 _ bud,←m _ root _ bud] using x
    obtain ⟨bud,root⟩ := v.sparse.2 _ _ x
    simpa [axisCol,o.1 _ bud,←m _ bud _ root] using x
  obtain ⟨post,ok,own,len⟩ := owners.graft owns.unique free claims nz
  exact ⟨post,ok,own,len,updated v.sparse o m edge (FiveStore.step_exact ok)⟩

#print axioms stageEq
#print axioms inactive
#print axioms fire
end PortChart.Exit.Sweeper
