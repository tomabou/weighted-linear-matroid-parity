import WordFieldDriver
import WordFieldLibrary
/-! Physical static placement for the four mask generators, always
returning directly to the sole rank callback, and all seven core ports.
None of their entry addresses depend on the input instance, future
query targets or results. The caller places its own dispatch code in
front/back and supplies the seven outgoing continuations. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

open WordField.Gate (blockCmd)
def pairSlot : Bool → Bool → Nat
  | false,false => 0
  | false,true => 1
  | true,false => 2
  | true,true => 3

def prepList (a : Recipe .rect (2*k) (4*k+1)) (pc : Nat) : List Piece :=
  ([(false,false),(false,true),(true,false),(true,true)] : List (Bool × Bool)).map fun e =>
    (blockCmd a.tab e.1 e.2,entry a pc .rank)

def middle (a : Recipe .rect (2*k) (4*k+1)) (pc : Nat) :=
  pc+length (list a (fun _=>0))

def producer (a : Recipe .rect (2*k) (4*k+1)) (pc : Nat) (rev border : Bool) :=
  middle a pc+length ((prepList a pc).take (pairSlot rev border))

def executable (a : Recipe .rect (2*k) (4*k+1)) (front : List Code)
    (out : Route→Nat) (back : List Code) :=
  library a front out (assemble (middle a front.length) (prepList a front.length)++back)

variable (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (out : Route→Nat) (back : List Code)

theorem corePort (t : Route) :
    Site (executable a front out back) (t.cmd a) (entry a front.length t) (out t) :=
  lookup _ _ _ _ _

omit [Field F] [DecidableEq F] in
theorem operation (o : Op F) :
    Site (executable a front out back) (edit a o) (entry a front.length (route o)) (out (route o)) :=
  editSite _ _ _ _ _

theorem factorPort (rev border : Bool) :
    Site (executable a front out back) (blockCmd a.tab rev border)
      (producer a front.length rev border) (entry a front.length .rank) := by
  have hit : (prepList a front.length)[pairSlot rev border]? =
      some (blockCmd a.tab rev border,entry a front.length .rank) := by
    cases rev <;> cases border <;> rfl
  have g:=siteAt hit (front++assemble front.length (list a out)) back
  have size : (front++assemble front.length (list a out)).length=middle a front.length := by
    rw [List.length_append,len];rfl
  rw [size,List.append_assoc _ _ back] at g
  exact g

theorem placement {s z : ForestLine.Executable.Frontline F P} {stage : Nat→Nat}
    (J : WordField.Gate.Spec) :
    Site (executable a front out back) (blockCmd a.tab J.rev J.border)
      (producer a front.length J.rev J.border) (entry a front.length .rank) ∧
    Site (executable a front out back) (edit a (J.op s z stage))
      (entry a front.length .rank) (out .rank) :=
  ⟨factorPort _ _ _ _ _ _,corePort _ _ _ _ .rank⟩

#print axioms placement
#print axioms operation
end WordRAM.FieldCPU
