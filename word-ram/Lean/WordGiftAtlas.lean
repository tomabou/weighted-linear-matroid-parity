import WordGiftNext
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
set_option maxHeartbeats 220000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}

def locAt (T : TensorBlocks.Table) (front rest : List Code) :=
  before T front rest+(5+4*gap T)

def adjust (T : TensorBlocks.Table) (front rest : List Code) (ex : Exits) : Exits:=
  {ex with edit:=fun
    | .rank=>locAt T front rest
    | t=>ex.edit t}

def returnTo (T : TensorBlocks.Table) (front rest : List Code) (resume : Nat) (suffix : List Code) :=
  renew (locAt T front rest) resume++suffix

def atlas (a : Recipe .rect (2*k) (4*k+1)) (front rest : List Code) (ex : Exits)
    (exit alt resume : Nat) (suffix back : List Code) :=
  image a front rest (adjust a.tab front rest ex) exit alt (returnTo a.tab front rest resume suffix) back

theorem seatRenew (cap : Small b ((deck a front rest ex exit alt (returnTo a.tab front rest resume suffix)).length+140)) :
    Lines b (locAt a.tab front rest) (renew (locAt a.tab front rest) resume)
      (image a front rest ex exit alt (returnTo a.tab front rest resume suffix) back):=by
  let g:=deck a front rest ex exit alt (returnTo a.tab front rest resume suffix)
  have u : g <+: image a front rest ex exit alt (returnTo a.tab front rest resume suffix) back:=by
    unfold image fullProgram stationed program executable library anchor
    simp only [List.append_assoc];exact List.prefix_append _ _
  obtain ⟨z,eq⟩:=u
  rw [←eq]
  let blockAt:=block a g {ex with appeal:=front.length} exit (before a.tab front rest) alt
  let base:=mid a.tab front rest [] ++ blockAt
  have sz : base.length=locAt a.tab front rest:=by
    rw [show base=mid a.tab front rest []++blockAt from rfl,List.length_append,sameLength]
    unfold blockAt;rw [lengthBlock];rfl
  have eq' : g++z=base++renew (locAt a.tab front rest) resume++(suffix++z):=by
    have w : g=base++returnTo a.tab front rest resume suffix:=deckEq
    rw [w,returnTo];simp only [List.append_assoc]
  rw [eq']
  refine ⟨?_,?_⟩
  · rw [deckLen,returnTo,List.length_append,renewLength] at cap
    rw [renewLength,locAt];exact cap.down (by omega)
  have e:=WordBootCell.embedded base (renew (locAt a.tab front rest) resume) (suffix++z)
  rw [sz] at e;exact e


theorem within {cmd : StencilCode.Cmd} (s : Site prog cmd p q) (cap : prog.length≤n) : p≤n:=by
  obtain ⟨f,b,eq,rfl⟩:=s
  rw [eq,link,List.length_append,List.length_append] at cap;omega

theorem interior (a : Recipe .rect (2*k) (4*k+1)) (front back : List Code) (ex : Exits)
    (exit : Nat) (cap : (fullProgram a front ex exit back).length≤n) (stop : ex.edit .rank≤n) :
    Inside a front ex exit n:=by
  let f:=anchor (front++Portal.roster front.length exit) (Portal.retry front.length ex)
  let o:=Joined.exits (front++Portal.roster front.length exit).length (Portal.retry front.length ex)
  let g:=Portal.Track.writers a front ex exit++back
  exact ⟨fun r=>within (Portal.Track.placed a front ex exit back (.project r)) cap,
    fun r=>within (factorPort a f o g r false) cap,within (corePort a f o g .rank) cap,stop⟩

#print axioms seatRenew
#print axioms interior
end Flow
end WordRAM.Native.Consult.Track
