import WordFieldBuild
import WordFieldGather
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
namespace Gate
open RollCode (Tape)
open StencilRelink (Buffer Frame)
open WordRAM.FieldCPU (Loaded)
variable {x y₁ : Tape F} {N D : Nat} {t : TensorBlocks.Table} {stage : Nat→Nat}

def occupied (z : Frontline F P) (stage : Nat→Nat) (p : Nat) :=
  (z.desk.shelf.axes.find? (fun i=>stage i=p)).isSome

def vacant (z : Frontline F P) (stage : Nat→Nat) (p : Nat) := !(occupied z stage p)

def rankOp (s z : Frontline F P) (stage : Nat→Nat) (p : Plan) :=
  installRank z stage (factors s.desk.shelf.M p).1 (factors s.desk.shelf.M p).2

theorem opening (v : s.desk.shelf.Sparse) (h : Model s name top S)
    (subset : ∀ i,live z i→live s i) (nz : s.desk.shelf.M d r≠0)
    (i j : Nat) :
    Op.rank (left (eval S) (vacant z name) false false (name d) (name r) i)
      (right (eval S) (occupied z name) false false (name d) (name r) j) =
    rankOp s z name (.openAt d r) := by
  have md : live s d := List.mem_append_left _ (v.2 _ _ nz).1
  have mr : live s r := List.mem_append_right _ (v.2 _ _ nz).2
  have piv:=h.eq d md r mr
  unfold rankOp installRank
  congr 1
  · funext p
    cases e : z.desk.shelf.axes.find? (fun i=>name i=p) with
    | none => simp [left,StencilClipGate.mask,vacant,occupied,scatter,e]
    | some u =>
      have m:=subset _ (List.mem_of_find?_eq_some e)
      have key : name u=p := by simpa using List.find?_some e
      have read:=h.eq _ m _ mr
      rw [key] at read
      simp [left,StencilClipGate.mask,StencilPivotScalar.raw,vacant,occupied,scatter,e,factors,read]
  · funext p
    cases e : z.desk.shelf.axes.find? (fun i=>name i=p) with
    | none => simp [right,StencilClipGate.mask,occupied,scatter,e]
    | some u =>
      have m:=subset _ (List.mem_of_find?_eq_some e)
      have key : name u=p := by simpa using List.find?_some e
      have read:=h.eq _ md _ m
      rw [key] at read
      simp [right,StencilClipGate.mask,StencilPivotScalar.raw,occupied,scatter,e,factors,read,piv,
        Field.div_eq_mul_inv]

theorem loadOpening (v : s.desk.shelf.Sparse) (h : Model s name top S)
    (subset : ∀ i,live z i→live s i) (nz : s.desk.shelf.M d r≠0)
    (ready : Ready N (vacant z name) (occupied z name) x)
    (buf : Buffer t S N b D x) (room : N≤64*b*b) (small : top≤N)
    (hd : x.ix 22=name d) (hr : x.ix 23=name r) :
    ∃ y, StencilCode.Runs (blockCmd t false false) x y (factor t*(N*b)) ∧
      Buffer t S N b D y ∧ Frame t N D x y ∧
      Loaded y N b D (rankOp s z name (.openAt d r)) := by
  have md : live s d := List.mem_append_left _ (v.2 _ _ nz).1
  have mr : live s r := List.mem_append_right _ (v.2 _ _ nz).2
  obtain ⟨y,e,o⟩:=form false false ready buf room
    (by rw [hd];exact Nat.lt_of_lt_of_le (h.lt _ md) small)
    (by rw [hr];exact Nat.lt_of_lt_of_le (h.lt _ mr) small)
    (by rw [hd,hr,←h.eq d md r mr];exact nz)
  rw [hd,hr] at o
  rw [←opening v h subset nz (x.ix 28) (x.ix 29)]
  exact ⟨y,e,o.buffer,o.frame,.change (.rank o.args)⟩

#print axioms loadOpening
end Gate
end WordField
