import WordGiftProjection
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

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

theorem depend {z₀ : Job} (h : front.length=rest.length) :
    maskPC a front ex exit z₀=maskPC a rest ex exit z₀:=by
  simp only [maskPC,headPC,stationed,program,executable,library,anchor,List.length_append,h]

theorem dependBlock (h : front.length=rest.length) :
    block a front ex exit p alt=block a rest ex exit p alt:=by
  simp only [block,lane,branch,depend h]

def before (T : TensorBlocks.Table) (front rest : List Code) :=
  Bridge.startAt T front rest+43

theorem sameLength (a : TensorBlocks.Table) (front rest more : List Code) :
    (mid a front rest more).length=before a front rest+more.length:=by
  let q:=Bridge.startAt a front rest
  change (landing a front q (rest++Sweep.script a q++more)).length=_
  rw [show landing a front q (rest++Sweep.script a q++more)=landing a front q rest++Sweep.script a q++more by
          simp only [landing,List.append_assoc],
      List.length_append,List.length_append,Bridge.unchanged];rfl

def pad (T : TensorBlocks.Table) (front rest more : List Code) :=
  List.replicate (before T front rest+(5+4*gap T+more.length)) (Code.ordinary .abort)

def extend (a : Recipe .rect (2*k) (4*k+1)) (front rest : List Code) (ex : Exits)
    (exit alt : Nat) (more : List Code) :=
  block a (pad a.tab front rest more) {ex with appeal:=front.length} exit (before a.tab front rest) alt++more

def deck (a : Recipe .rect (2*k) (4*k+1)) (front rest : List Code) (ex : Exits)
    (exit alt : Nat) (more : List Code) :=mid a.tab front rest (extend a front rest ex exit alt more)

theorem deckLen :
    (deck a front rest ex exit alt more).length=before a.tab front rest+(5+4*gap a.tab+more.length):=by
  rw [deck,sameLength,extend,List.length_append,lengthBlock]

theorem deckEq :
    deck a front rest ex exit alt more =
      mid a.tab front rest [] ++
        block a (deck a front rest ex exit alt more) {ex with appeal:=front.length}
          exit (before a.tab front rest) alt++more:=by
  have h : (deck a front rest ex exit alt more).length=(pad a.tab front rest more).length:=by
    rw [deckLen,pad,List.length_replicate]
  rw [dependBlock h]
  simp only [deck,mid,landing,extend,List.append_assoc,List.append_nil]

def image (a : Recipe .rect (2*k) (4*k+1)) (front rest : List Code) (ex : Exits)
    (exit alt : Nat) (more back : List Code) :=
  fullProgram a (deck a front rest ex exit alt more) {ex with appeal:=front.length} exit back

theorem positioned (cap : Small b ((deck a front rest ex exit alt more).length+140)) :
    Lines b (before a.tab front rest) (block a (deck a front rest ex exit alt more)
      {ex with appeal:=front.length} exit (before a.tab front rest) alt)
      (image a front rest ex exit alt more back):=by
  let g:=deck a front rest ex exit alt more
  have u : g <+: image a front rest ex exit alt more back:=by
    unfold image fullProgram stationed program executable library anchor
    simp only [List.append_assoc];exact List.prefix_append _ _
  obtain ⟨z,eq⟩:=u
  rw [←eq]
  have w:=deckEq (a:=a) (front:=front) (rest:=rest) (ex:=ex) (exit:=exit) (alt:=alt) (more:=more)
  have le : (mid a.tab front rest []).length=before a.tab front rest:=by rw [sameLength];rfl
  have midAt:=WordBootCell.embedded (mid a.tab front rest [])
    (block a g {ex with appeal:=front.length} exit (before a.tab front rest) alt) (more++z)
  rw [le,←List.append_assoc,←w] at midAt
  refine ⟨?_,midAt⟩
  rw [lengthBlock]
  rw [deckLen] at cap;exact cap.down (by omega)

#print axioms positioned
end Flow
end WordRAM.Native.Consult.Track
