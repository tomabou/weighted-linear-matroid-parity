import WordFieldPaintLoop
import WordFieldPaintPlan
import WordFieldArena
/-! The writer derives both physical masks from three-word records.
Words 0 and 2 are the post-edit block and active slot. Retired,
unallocated or temporarily absent axes have a sentinel in word 2. -/
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
namespace Painter
open Gate (Spec spec mask Selected)
open RollCode (Tape)
open StencilRelink (Buffer)
open StencilCode (Runs)
open StencilPort (header)
variable {N high limit target D : Nat} {X Y : Tape F}
    {stage : Nat→Nat} {J : Spec} {M : Mode} {t : TensorBlocks.Table}


def base (D N : Nat) := D+N*9

structure Directory (z : Frontline F P) (stage : Nat→Nat) (N : Nat)
    (X : Tape F) (start : Nat) : Prop where
  liveAt : ∀ i,live z i → X.ix (start+3*stage i)=z.desk.s.g.block i ∧
    X.ix (start+3*stage i+2)=stage i
  blank : ∀ p,p<N → (∀i,live z i → p≠stage i) → N<X.ix (start+3*p+2)

structure Rig (X : Tape F) (t : TensorBlocks.Table) (N D limit target : Nat)
    (stage : Nat→Nat) (J : Spec) : Prop extends Space X N where
  lane : X.ix 27=base D N
  room : X.ix 16≤X.ix (header t+1)
  cap : X.ix 1=N
  lim : X.ix 14=limit
  targetAt : X.ix 15=target
  tip : X.ix 28=J.tipSlot stage
  bud : X.ix 29=J.budSlot stage

theorem preserved (h : Progress M X Y N) (rig : Rig X t N D limit target stage J)
    (buf : Buffer t S N b D X) : Buffer t S N b D Y := by
  apply WordRAM.FieldCPU.Arena.preserve buf _ h.same
  intro i pi
  have lo:=rig.low
  have mid:=rig.mid
  have src:=rig.src
  have room:=rig.room
  have lane:=rig.lane
  have hdr : 30<header t := by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  unfold base at lane
  unfold WordRAM.FieldCPU.Arena.pinned at pi
  exact h.keep _ (by unfold quiet kept;omega) (by omega)

theorem entry (dir : Directory z stage N X (X.ix 16))
    (f : Formula z stage N J M limit target)
    (rig : Rig X t N D limit target stage J)
    (h : Progress M X Y N) (i : Nat) (hi : i<N) :
    (Y.ix (X.ix 27+i),Y.ix (X.ix 30+i))=
      ((mask z stage J.lhs (!J.rev) i).toNat,(mask z stage J.rhs J.rev i).toNat) := by
  rw [h.value _ hi, record,rig.lim,rig.targetAt,rig.cap]
  unfold Gate.mask
  cases e : z.desk.shelf.axes.find? (fun j=>stage j=i) with
  | none =>
    have off:=dir.blank i hi (fun _ m=>Gate.missing e m)
    simp only [choose,ite_eq_left off]
    exact f.stale
  | some j =>
    have liveAt:=List.mem_of_find?_eq_some e
    have key : stage j=i:=by simpa using List.find?_some e
    subst i
    obtain ⟨a,b⟩:=dir.liveAt _ liveAt
    rw [a,b];exact f.fresh j liveAt

theorem prepare (dir : Directory z stage N X (X.ix 16))
    (f : Formula z stage N J M limit target)
    (rig : Rig X t N D limit target stage J) (buf : Buffer t S N b D X)
    (a : Agree s z name stage top high) (safe : Gate.Safe s z J) (small : high≤N) :
    ∃ Y, Runs (cmd M) X Y (45*N+3) ∧
      Buffer t S N b D Y ∧ Selected J z stage N Y ∧ Progress M X Y N := by
  obtain ⟨Y,run,h⟩:=sweep M rig.toSpace
  have lo:=rig.low
  have mid:=rig.mid
  have pos:=Nat.lt_of_lt_of_le buf.live.positive buf.live.narrow
  have q (i : Nat) (hi : 22≤i) (lt : i≤30) : Y.ix i=X.ix i :=
    h.keep i (by unfold quiet kept;omega) (.inl (by omega))
  have left : Y.ix 28=J.tipSlot stage := (q 28 (by decide) (by decide)).trans rig.tip
  have right : Y.ix 29=J.budSlot stage := (q 29 (by decide) (by decide)).trans rig.bud
  have flip : (Gate.flip Y).ix 27=X.ix 30:=q 30 (by decide) (by decide)
  refine ⟨Y,run,preserved h rig buf,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩,left,right⟩,h⟩
  · rw [q 27 (by decide) (by decide)];omega
  · intro i hi
    rw [q 27 (by decide) (by decide)]
    exact (Prod.mk.inj (entry dir f rig h i hi)).1
  · rw [flip];omega
  · intro i hi
    rw [flip,Gate.unchanged _ _ (by omega) (by omega) (by omega)]
    exact (Prod.mk.inj (entry dir f rig h i hi)).2
  · rw [left,Spec.tipSlot];split
    next b=>exact Nat.lt_of_lt_of_le (a.lt _ (safe.fresh b).1) small
    exact pos
  rw [right,Spec.budSlot];split
  next b=>exact Nat.lt_of_lt_of_le (a.lt _ (safe.fresh b).2) small
  exact pos

#print axioms prepare
end Painter
end WordField
