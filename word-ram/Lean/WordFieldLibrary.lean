import WordFieldSession
/-! One relocatable, field- and input-independent block of native
entry points. Return addresses are static jumps back to the host.
They may be shared (e.g. to branch on a caller-owned continuation
register), or distinct. -/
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

open StencilCode (size)
abbrev Piece := StencilCode.Cmd × Nat

def length : List Piece → Nat
  | [] => 0
  | (c,_)::xs => size c+1+length xs

def assemble (pc : Nat) : List Piece → List Code
  | [] => []
  | (c,r)::xs => place c pc r ++ assemble (pc+size c+1) xs

theorem len (pc : Nat) (xs : List Piece) :
    (assemble pc xs).length=length xs := by
  induction xs generalizing pc with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨c,r⟩:=z
    simp only [assemble,length,List.length_append,place,List.length_map,StencilCode.length,
      List.length_cons,List.length_nil,ih]

theorem siteAt {c : StencilCode.Cmd} {i : Nat} {xs : List Piece}
    (e : xs[i]?=some (c,ret)) (front back : List Code) :
    Site (front++assemble front.length xs++back) c
      (front.length+length (xs.take i)) ret := by
  induction xs generalizing front i with
  | nil => simp at e
  | cons z xs ih =>
    obtain ⟨d,r⟩:=z
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩:=e
      refine ⟨front,assemble (front.length+size d+1) xs++back,?_,?_⟩
      · simp only [link,assemble,List.append_assoc]
      simp only [List.take_zero,length,Nat.add_zero]
    | succ i =>
      rw [List.getElem?_cons_succ] at e
      have p:=ih e (front++place d front.length r)
      have hl : (place d front.length r).length=size d+1 := by
        simp [place,StencilCode.length]
      simp only [List.length_append,hl,List.append_assoc,Nat.add_assoc] at p
      simpa only [List.take_succ_cons,length,assemble,List.append_assoc,Nat.add_assoc] using p

inductive Route where
  | consult
  | rank
  | erase (col : Bool)
  | shear (col : Bool)
  | flush

def Route.num : Route→Nat
  | .consult => 0
  | .rank => 1
  | .erase false => 2
  | .erase true => 3
  | .shear false => 4
  | .shear true => 5
  | .flush => 6

def Route.cmd (a : Recipe .rect (2*k) (4*k+1)) : Route→StencilCode.Cmd
  | .consult => StencilRawRead.cmd a.tab
  | .rank => StencilEdit.cmd a .rank
  | .erase col => StencilEdit.cmd a (.retire col)
  | .shear col => StencilShearLoop.cmd a.tab col
  | .flush => StencilBufferIO.flush a

def route : Op F→Route
  | .rank _ _ => .rank
  | .retireCol _ => .erase true
  | .retireRow _ => .erase false
  | .row _ _ _ => .shear false
  | .col _ _ _ => .shear true
  | .reset => .flush

def list (a : Recipe .rect (2*k) (4*k+1)) (out : Route→Nat) : List Piece :=
  ([.consult,.rank,.erase false,.erase true,.shear false,.shear true,.flush] : List Route).map
    (fun t=>(t.cmd a,out t))

def entry (a : Recipe .rect (2*k) (4*k+1)) (pc : Nat) (t : Route) :=
  pc+length ((list a (fun _=>0)).take t.num)

def library (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (out : Route→Nat)
    (back : List Code) := front++assemble front.length (list a out)++back

theorem lookup (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (out : Route→Nat)
    (back : List Code) (t : Route) :
    Site (library a front out back) (t.cmd a) (entry a front.length t) (out t) := by
  have atIndex : (list a out)[t.num]?=some (t.cmd a,out t) := by
    cases t with
    | consult | rank | flush => rfl
    | erase col | shear col => cases col <;> rfl
  have addr : entry a front.length t=front.length+length ((list a out).take t.num) := by
    cases t with
    | consult | rank | flush => rfl
    | erase col | shear col => cases col <;> rfl
  rw [addr]
  exact siteAt atIndex front back

omit [Field F] [DecidableEq F] in
theorem editSite (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (out : Route→Nat)
    (back : List Code) (o : Op F) :
    Site (library a front out back) (edit a o) (entry a front.length (route o)) (out (route o)) := by
  have eq : edit a o=(route o).cmd a := by cases o <;> rfl
  rw [eq];exact lookup _ _ _ _ _

#print axioms lookup
#print axioms editSite
end WordRAM.FieldCPU
