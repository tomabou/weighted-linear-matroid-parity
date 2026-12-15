import WordGiftDevelop
import WordGaugeDecode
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

open Low32.Chrono.Tint.Photo (photograph)
variable {h₀ h₁ : Mem b}

/-- Minimal signed metadata locations used by the physical edit engine. -/
structure Surface (h y : Mem b) : Prop where
  retain : ∀p, p=2 ∨ p=5 ∨ p=7 ∨ p=14 → ∀i j,get y .gram p i j=get h .gram p i j
  read : ∀k,k≤1→∀i,get y .gram 13 i k=get h .gram 13 i k
  keep : ∀j,j≤19→j≠3→(j<12∨14<j)→∀i,get y .gram 8 j i=get h .gram 8 j i

theorem View.surface (v : View h₀ h₁) (sm : Small b 66) : Surface h₀ h₁ :=
  ⟨fun p l=>v.safe p (sm.down (by omega)) (by omega) (by omega) (by omega),
    fun k l=>v.high k (by omega),fun j l ne _=>v.active j (by omega) ne⟩

theorem Surface.flags (u : Surface h₀ h₁) (v : Flags h₀ N A₀) :
    Flags h₁ N A₀:=by
  have p:=u.keep
  refine ⟨fun i mi=>(p 0 (by decide) (by decide) (by decide) _).trans (v.rows i mi),
    ⟨?_,?_,v.active.room⟩,?_,liftRole v.role (fun j _ hi=>p j (by omega) (by omega) (by omega))⟩
  · intro i mi;rw [p 4 (by decide) (by decide) (by decide)];exact v.active.toTable i mi
  · intro i mi;unfold Relay.parent Relay.key;rw [p 4 (by decide) (by decide) (by decide)]
    exact v.active.valid i mi
  intro i mi;unfold Entry.view;rw [p 19 (by decide) (by decide) (by decide)];exact v.gate i mi

theorem Surface.post (h : Surface H.main G.main) (flags : Flags G.main (physical inp.n) s.line.desk)
    (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (tab : TripleTable G V M m (highRows inp) (highWidth inp) K) :
    FrameIn T inp sc s name S X G n top Q V M D₀ m K:=by
  have k:=r.bank.ordered
  have j:=r.bank.mask
  have g:=h.retain
  exact ⟨r.en,r.dir,r.model,r.small,r.archive,r.narrow,
    ⟨tab,r.bank.keys,(h.read 1 (by decide) _).trans r.bank.saved,
      fun _ mi=>(h.read 0 (by decide) _).trans (r.bank.ptr _ mi), r.bank.prices,
      ⟨fun _ mi=>(g 14 (by decide) _ _).trans (k.left _ mi),
       fun _ mi=>(g 14 (by decide) _ _).trans (k.right _ mi),
       fun _ mi=>(g 14 (by decide) _ _).trans (k.keys _ mi),
       (g 5 (by decide) _ _).trans k.count⟩,
      ⟨fun _ mi=>(g 2 (by decide) _ _).trans (j.first _ mi),
       fun _ mi=>(g 2 (by decide) _ _).trans (j.last _ mi),
       fun _ mi _ mj=>(g 7 (by decide) _ _).trans (j.bits _ mi _ mj)⟩⟩,
    flags.rows,flags.active⟩

theorem Surface.trans (u : Surface h₀ h₁) (v : Surface h₁ Y) : Surface h₀ Y:=
  ⟨fun p l i j=>(v.retain p l i j).trans (u.retain p l i j),
    fun k l i=>(v.read k l i).trans (u.read k l i),
    fun j l ne ok i=>(v.keep j l ne ok i).trans (u.keep j l ne ok i)⟩

theorem away (u : Decode.Pad h₀ h₁) (p : Nat) (sp : Small b p) (ne : p≠8) (i j : Nat) :
    get h₁ .gram p i j=get h₀ .gram p i j:=by
  have t : Small b (idx b i).val:=(idx b i).isLt
  have eq : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq t)
  simpa only [get,eq] using u.gr p sp _ t (.inl ne) j

theorem scanned (u : Decode.Pad h₀ h₁) (sm : Small b 66) : Surface h₀ h₁:=
  ⟨fun p l=>away u p (sm.down (by omega)) (by omega),
   fun k _ i=>away u 13 (sm.down (by decide)) (by decide) i k,
   fun j l _ ok=>u.gr 8 (sm.down (by decide)) j (sm.down (by omega)) (.inr ok)⟩
#print axioms Surface.post

end Grow
end Flow
end WordRAM.Native.Consult.Track
