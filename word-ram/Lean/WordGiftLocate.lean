import WordGiftAwake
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


namespace Grow
open Bias (Focused)
open Bias.Account (Ledger Seen)
open Bias.Account.Seeds (Kept)
open Bias.Account.Rise (Layout Provider)
open Tint.Photo (Taken Archive)
open PortController (grand)

open Low32.Salary.Gather (desc)
open WordClockMin (role)
variable {u₀ : Sheet F P} {buf : Nat→Nat→Int} {tag ctr : Nat→Nat}
  {V' : Store} {M' : Nat→Int} {E₄ : File b}
  {D₁ E₅ : PortLedger.Record} {rd : Ready sc inp s}
  {W billMax maxRows : Nat}
set_option maxHeartbeats 650000
set_option maxRecDepth 5300

open Reentry (ReadyFile)

open WordBootCursor (write_read)
variable {tail : List Code}

def station (q : Nat) := headers++Bias.Account.Rise.block (q+6)
theorem stationLength : (station q).length=106:=rfl

def destination (t : TensorBlocks.Table) (front rest : List Code) := locAt t front rest+25

def extension (t : TensorBlocks.Table) (front rest suffix : List Code) :=
    station (destination t front rest)++suffix

def fixed (a : Recipe .rect (2*k) (4*k+1)) (front rest : List Code) (ex : Exits)
    (exit alt : Nat) (suffix back : List Code) :=
  atlas a front rest ex exit alt (destination a.tab front rest)
    (extension a.tab front rest suffix) back

abbrev limitPC (a : Recipe .rect (2*k) (4*k+1)) (front rest : List Code) (ex : Exits)
    (exit alt : Nat) (suffix : List Code) :=
  (deck a front rest (adjust a.tab front rest ex) exit alt
    (returnTo a.tab front rest (destination a.tab front rest)
      (extension a.tab front rest suffix))).length+140

theorem location (cap : Small b (limitPC a front rest ex exit alt suffix)) :
    SiteAt b (destination a.tab front rest) (fixed a front rest ex exit alt suffix back):=by
  let q:=destination a.tab front rest
  let e:=adjust a.tab front rest ex
  let g:=deck a front rest e exit alt (returnTo a.tab front rest q (extension a.tab front rest suffix))
  have u : g <+: fixed a front rest ex exit alt suffix back:=by
    unfold fixed atlas image fullProgram stationed program executable library anchor
    simp only [List.append_assoc];exact List.prefix_append _ _
  obtain ⟨z,eq⟩:=u
  let blockAt:=block a g {e with appeal:=front.length} exit (before a.tab front rest) alt
  let base:=mid a.tab front rest [] ++ blockAt ++ renew (locAt a.tab front rest) q
  have sz : base.length=q:=by
    rw [show base=mid a.tab front rest []++blockAt++renew (locAt a.tab front rest) q from rfl,
      List.length_append,List.length_append,sameLength,renewLength]
    unfold blockAt;rw [lengthBlock];rfl
  have eq' : g++z=base++headers++(Bias.Account.Rise.block (q+6)++(suffix++z)):=by
    have w : g=mid a.tab front rest []++blockAt++returnTo a.tab front rest q
        (extension a.tab front rest suffix):=deckEq
    rw [w,returnTo,extension,station]
    simp only [base,q,List.append_assoc]
  have pc : Small b (q+105):=by
    unfold limitPC at cap
    rw [deckLen,returnTo,List.length_append,renewLength] at cap
    unfold q destination locAt;exact cap.down (by omega)
  rw [←eq,eq']
  refine ⟨⟨pc.down (by change q+6≤q+105;omega),?_⟩,pc,base++headers,suffix++z,?_,?_⟩
  · have e:=WordBootCell.embedded base headers (Bias.Account.Rise.block (q+6)++(suffix++z))
    rw [sz] at e;exact e
  · rw [List.length_append,sz];rfl
  rw [List.length_append,sz,List.append_assoc]
  simp only [List.append_assoc];rfl

#print axioms location

end Grow
end Flow
end WordRAM.Native.Consult.Track
