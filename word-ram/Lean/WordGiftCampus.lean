import WordGiftWired
import WordFieldPaintPort
import WordGaugeDirectory
import WordThreadPortal
/-! Append the five writers after all existing calls. No relocation
of the bootstrap, release, query or edit entry points is required. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 120000
set_option maxRecDepth 9500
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

namespace Portal.Track
open Portal (ports offset)
open Joined (Exits exits)
open WordField.Painter (Job Rig Progress)
open WordField.Gate (blockCmd)
open ForestLine.Executable
variable {out : Exits} {exit : Nat} {job : Job}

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
end Portal.Track
end WordRAM.FieldCPU
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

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





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Bridge
def startAt (T : TensorBlocks.Table) (front rest : List Code) :=
  (landing T front 0 rest).length

theorem unchanged (T : TensorBlocks.Table) (front rest : List Code) (q : Nat) :
    (landing T front q rest).length=startAt T front rest:=by
  simp only [startAt,landing,List.length_append,Gift.Restore.exit,Gift.exitLen,Gift.spendLen,
    Gift.endPC,Gift.landing,Gift.arm,Pull.beforeLen,Gift.dest,Debt.visitLen,
    Gift.entrance,Gift.lead_len,Gift.leadLowLen,Gift.leadRankLen,Gift.Restore.beforeLen,firstSize]

def mid (T : TensorBlocks.Table) (front rest extra : List Code) :=
  let q:=startAt T front rest
  landing T front q (rest++Sweep.script T q++extra)

def entry (a : Recipe .rect (2*k) (4*k+1)) (front rest extra : List Code) (ex : Exits)
    (exit : Nat) (back : List Code) :=
  Portal.Track.fullProgram a (mid a.tab front rest extra) {ex with appeal:=front.length} exit back

variable {extra : List Code}
theorem setup
    (size : Small b (startAt a.tab front rest+43)) :
    Sweep.Bound a.tab b (startAt a.tab front rest) (entry a front rest extra ex exit back):=by
  have t : (landing a.tab front (startAt a.tab front rest) rest)++Sweep.script a.tab (startAt a.tab front rest)
      <+:entry a front rest extra ex exit back:=by
    apply List.IsPrefix.trans (l₂:=mid a.tab front rest extra)
    · refine ⟨extra,?_⟩
      simp only [mid,landing,List.append_assoc]
    unfold entry Portal.Track.fullProgram Portal.Track.stationed Portal.Track.program executable library Portal.Track.anchor
    simp only [List.append_assoc];exact List.prefix_append _ _
  obtain ⟨tail,k⟩:=t
  apply Sweep.bound
  rw [←k]
  refine ⟨size,?_⟩
  have e:=WordBootCell.embedded (landing a.tab front (startAt a.tab front rest) rest)
    (Sweep.script a.tab (startAt a.tab front rest)) tail
  rw [unchanged] at e
  exact e

open FieldCPU.Repair.Reseat
theorem seats (a : Recipe .rect (2*k) (4*k+1)) (ex₀ ex : Exits) (resume halt alt exit : Nat)
    (init extra rest extend back : List Code) :
    let front:=zone a ex₀ resume halt alt init extra
    let q:=startAt a.tab front rest
    let g:=mid a.tab front rest extend
    entry a front rest extend ex exit back =
      Campus.guarded a ex₀ resume halt alt
        (tail a ex q exit (rest++Sweep.script a.tab q++extend)) init extra
        (Portal.Track.writers a g {ex with appeal:=front.length} exit++back):=by rfl

theorem installed (a : Recipe .rect (2*k) (4*k+1)) (ex : Exits) (exit : Nat) (front rest extra back : List Code)
    (cap : Small b ((mid a.tab front rest extra).length+140)) (stop : Small b exit) :
    let q:=startAt a.tab front rest
    let after:=rest++Sweep.script a.tab q++extra
    Station a b q exit front after (entry a front rest extra ex exit back) ∧
    Sweep.Bound a.tab b q (entry a front rest extra ex exit back):=by
  intro q after
  obtain ⟨u,v,w,l,x⟩:=placed a ex q exit after front
    (Portal.Track.writers a (mid a.tab front rest extra) {ex with appeal:=front.length} exit++back) cap stop
  refine ⟨⟨u,v,w,l,x⟩,setup ?_⟩
  have eq : (mid a.tab front rest extra).length=q+43+extra.length:=by
    change (landing a.tab front q after).length=_
    rw [show landing a.tab front q after=landing a.tab front q rest++Sweep.script a.tab q++extra by
          simp only [landing,after,List.append_assoc],
      List.length_append,List.length_append,unchanged];rfl
  rw [eq] at cap; exact cap.down (by unfold q at *;omega)

#print axioms installed
#print axioms setup
#print axioms seats
end Bridge
end WordRAM.Native.Consult.Track
