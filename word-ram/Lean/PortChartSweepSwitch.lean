import PortChartSweepDriver

/-! A single instruction sequence for both orientations. The first executed arm resets its branch guards equal after reading the sparse chart. -/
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

namespace Driver
open StencilCode ParityMachine
open StencilShearScalar (Labels)
open RollCode (setI)
open StencilPort (header)
variable {v y : Tape F} {e : Cue} {cs : List Cue} {m j' : Nat}

variable [DecidableEq F]

def shut (x : Tape F) := StencilCode.act x (.mov 18 19)

omit [DecidableEq F] in
theorem shutHold (x : Tape F) : StencilQuiet.Hold x (shut x) := by
  refine ⟨?_,fun _ _ _=>rfl⟩
  intro i g
  unfold StencilQuiet.Fixed at g
  simp [shut,StencilCode.act,RollCode.setI,ParityMachine.put,show i≠18 by omega]

omit [DecidableEq F] in
theorem closed (x : Tape F) : (shut x).ix 18=(shut x).ix 19 := by
  simp [shut,StencilCode.act,RollCode.setI,ParityMachine.put]

def arm (t : Table) (col : Bool) : StencilCode.Cmd :=
  StencilShearOne.cmd t col ;;ₜ .atom (.mov 18 19)

def fork (t : Table) : StencilCode.Cmd :=
  .loop 18 19 (arm t false) ;;ₜ .loop 19 18 (arm t true)

theorem selected (tagged : x.ix 18=tag e) (one : x.ix 19=1)
    (exec : StencilCode.Runs (StencilShearOne.cmd t e.column) x y m) :
    StencilCode.Runs (fork t) x (shut y) (m+5) := by
  obtain ⟨n,h,bound⟩ := exec
  have l := closed y
  have done : StencilCode.Eval (arm t e.column) x (shut y) (n+1) := .seq h (.atom _ _)
  unfold tag at tagged
  cases c : e.column with
  | false =>
    rw [c] at done tagged
    have low : x.ix 18<x.ix 19 := by rw [tagged,one];decide
    exact ⟨_,.seq (.again low done (.stop (Nat.le_of_eq l.symm))) (.stop (Nat.le_of_eq l)),by omega⟩
  | true =>
    rw [c] at done tagged
    have low : x.ix 19<x.ix 18 := by rw [tagged,one];decide
    exact ⟨_,.seq (.stop (Nat.le_of_lt low)) (.again low done (.stop (Nat.le_of_eq l))),by omega⟩

def body (t : Table) : StencilCode.Cmd := fetch ;;ₜ fork t

theorem step (input : Input D x (e::cs)) (buf : Buffer t store N b D x)
    (room : N≤64*b*b) (legal : e.Legal N)
    (ok : FiveStore.step store (e.code F)=some post) :
    ∃ y,StencilCode.Runs (body t) x y (StencilShearOne.fee t b+14) ∧
      Buffer t post N b D y ∧ Frame t N D x y ∧ Advanced D x y := by
  have big := StencilShearOne.big buf
  have low := StencilQuiet.low t
  obtain ⟨labels,tagged,one⟩ := decode big input
  obtain ⟨start,f⟩ := StencilShearOne.low buf (hold x)
  obtain ⟨v,exec,after,g,keep⟩ := StencilShearOne.run (col:=e.column)
    start room labels legal.1 legal.2.1 legal.2.2 ok
  obtain ⟨finish,p⟩ := StencilShearOne.low after (shutHold v)
  have run := (fetched x).seq (selected tagged one exec)
  have cur := cursor buf
  refine ⟨_,run.mono (by omega),finish,(f.trans g).trans p,?_,?_⟩
  · have m := keep 25 (by omega)
    simp [shut,StencilCode.act,RollCode.setI,ParityMachine.put,m,cur.ptr]
  intro i key
  have m := keep i (by omega)
  simp [shut,StencilCode.act,RollCode.setI,ParityMachine.put,show i≠18 by omega,m,cur.fixed i key]

#print axioms selected
#print axioms step
end Driver
end PortChart.Exit.Sweeper
