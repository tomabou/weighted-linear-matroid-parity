import WordFieldPaintReady
import WordGaugeDirectory
import WordThreadPortal
/-! Append the five writers after all existing calls. No relocation
of the bootstrap, release, query or edit entry points is required. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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

namespace Portal
open Joined (Exits exits)
open WordField.Painter (Job Rig Progress)
open WordField.Gate (blockCmd)
open ForestLine.Executable
variable {out : Exits} {exit : Nat} {job : Job}

def headPC (front : List Code) (o : Exits) (exit : Nat) :=
  (anchor (front++roster front.length exit) (retry front.length o)).length

def ports (a : Recipe .rect (2*k) (4*k+1)) (pc : Nat) :=
  ([.release,.project false,.project true,.attach false,.attach true] : List Job).map fun j=>
    (WordField.Painter.cmd j.mode,producer a pc j.rev j.border)

def offset : Job→Nat
  | .release=>0
  | .project false=>1
  | .project true=>2
  | .attach false=>3
  | .attach true=>4

def maskPC (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (o : Exits)
    (exit : Nat) (j : Job) :=
  (stationed a front o exit []).length + length ((ports a (headPC front o exit)).take (offset j))

def writers (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (o : Exits)
    (exit : Nat) :=
  assemble (stationed a front o exit []).length (ports a (headPC front o exit))

abbrev fullProgram (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (o : Exits)
    (exit : Nat) (back : List Code) :=
  stationed a front o exit (writers a front o exit++back)

theorem placed (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (o : Exits)
    (exit : Nat) (back : List Code) (j : Job) :
    Site (fullProgram a front o exit back) (WordField.Painter.cmd j.mode)
      (maskPC a front o exit j) (producer a (headPC front o exit) j.rev j.border) := by
  have atIndex : (ports a (headPC front o exit))[offset j]?=some
      (WordField.Painter.cmd j.mode,producer a (headPC front o exit) j.rev j.border) := by
    cases j with
    | release=>rfl
    | project r | attach r=>cases r <;> rfl
  have eq : fullProgram a front o exit back=
      stationed a front o exit []++writers a front o exit++back := by
    simp only [fullProgram,stationed,program,executable,library,List.append_assoc,List.append_nil]
  rw [eq]
  exact siteAt atIndex _ _

variable {s z : Frontline F P} {stage : Nat→Nat}
  {J : WordField.Gate.Spec} {limit target : Nat}

theorem three (f : WordField.Painter.Fits z stage N J job limit target) :
    let q:=fullProgram a front out exit back
    let pc:=headPC front out exit
    Site q (WordField.Painter.cmd job.mode) (maskPC a front out exit job)
      (producer a pc J.rev J.border) ∧
    Site q (blockCmd a.tab J.rev J.border) (producer a pc J.rev J.border) (entry a pc .rank) ∧
    Site q (edit a (J.op s z stage)) (entry a pc .rank) (out.edit .rank) := by
  refine ⟨?_,placement a (anchor (front++roster front.length exit) (retry front.length out))
    (exits (front++roster front.length exit).length (retry front.length out)) (writers a front out exit++back) J⟩
  have e:=placed a front out exit back job
  rw [←f.rev,←f.signed] at e
  exact e

theorem directory (h : Pane.Directory b n D N X z stage)
    (rig : Rig X a.tab N D limit target stage J) :
    WordField.Painter.Directory z stage N X (X.ix 16) := by
  have eq (k : Nat) : X.ix 16+3*k=Pane.address D N k := by
    have t:=rig.lane
    have p:=rig.src
    have q:=rig.mid
    unfold WordField.Painter.base at t
    unfold Pane.address;omega
  refine ⟨?_,?_⟩
  · intro i m
    obtain head:=h.hdr i m
    rw [eq];exact ⟨head.block,head.label⟩
  intro p lo off
  have empty : ¬Pane.live z stage p:=by
    rintro ⟨i,mi,e⟩;exact off _ mi e.symm
  rw [eq,h.absent p lo empty];omega

#print axioms three
#print axioms directory
end Portal
end WordRAM.FieldCPU
