import WordFieldPaintPort
import WordFieldWrap
import WordThreadAliasPortal
/-! Version with one real header indirection for current-table label
IDs. The existing five append-only mask writers are unchanged. -/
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

namespace Portal.Alias
open Joined (Exits exits)
open WordField.Painter (Job Rig Progress)
open WordField.Gate (blockCmd)
open ForestLine.Executable
variable {out : Exits} {exit : Nat} {job : Job}

theorem Map.doors (m : Map a b pc out q) : Doors b pc out q :=
  ⟨m.pick.low,m.push,m.setup,m.process,m.hit,m.miss⟩

def headPC (front : List Code) (o : Exits) (exit : Nat) :=
  (anchor (front++roster front.length exit) (retry front.length o)).length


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



#print axioms three
end Portal.Alias
end WordRAM.FieldCPU

namespace WordRAM.Native.Consult.Alias
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}



variable {Y Z : Tape F} {l gatePc exit stage : Nat} {js : List Nat}

/- The roster cursor at 27 may move. Every other high word is frozen. -/

variable {es : List (FiveStore.Op F)} {bills reads host : Nat} {post : Machine b f→Prop}

theorem probeDriver (h : Enabled T sc inp s)
    (weights : Ix b → Word b) (L : Sequence a b (gatePc+5) pc hit emptyPc ret exit prog)
    (beginLoop : Lines b gatePc save prog)
    (size : xs.length < 2^d)
    (mem : LoadedTree X b f base m (grow d 0 xs))
    (headers : ∀ z∈xs, AliasHeader b n X s.line name (owner z) z.1)
    (model : WordField.Model s.line name top S) (fit : top ≤ physical inp.n)
    (entries : ListOK (Listing h X role o xs owner dec R w M V name b n m) X n l (s.line.desk.domain role))
    (cur : X.ix 27=l) (pos : σ.pc.val=gatePc)
    (bank : Banks H m R w u A M V)
    (saved : Display C x X σ n)
    (start : Start prog inp (pack x X (hit+20)) n)
    (space : Small b (n+(s.line.desk.domain role).length*bump a inp))
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (tail : ∀ (τ : State b f) (J : File b) (Z : Tape F) (z : Nat),
      z ≤ n+(s.line.desk.domain role).length*bump a inp →
      Banks J m R w u A M V →
      Buffer a.tab S (physical inp.n) (width inp.n) D Z → Same X Z →
      Z.ix 27=l+3*skips s (s.line.desk.domain role) →
      Start prog inp (pack x Z (hit+20)) z →
      Stops C x Z (s.line.desk.probe role) z ret exit τ →
      Driver a C inp weights prog post S es bills ⟨τ,J⟩ reads host) :
    Driver a C inp weights prog post S es bills ⟨σ,H⟩ reads
      ((s.line.desk.domain role).length*rate a inp d R w + 8+host) := by
  obtain ⟨τ,J,Z,t,z,go,lim,low,v,bf,same,key,st,exit⟩ :=
    probe h weights L beginLoop size mem headers model fit entries cur pos bank saved start space buf
  exact Driver.pad (Nat.le_refl _) (Nat.add_le_add_right lim host)
    (.host go (tail τ J Z z low v bf same key st exit))

#print axioms probeDriver
end WordRAM.Native.Consult.Alias
