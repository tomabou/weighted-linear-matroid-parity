import WordGiftLitePrime
import WordGiftShift
import WordHighCross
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


open Cross (Weak Light)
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



open Virtual.Feed (Quoted quoteBill rows Register)
open WordAudit.Foreign.Weave (emit)
set_option maxHeartbeats 900000

def baseAt (T : TensorBlocks.Table) (n : Nat):=WordAudit.Clock.Agenda.shift (directory T n) (physical n)

def prebill (T : TensorBlocks.Table) (n m : Nat):=
  77+1481*physical n+WordAudit.Clock.Agenda.Selector.warm (physical n)+
  quoteBill m (baseAt T n) (physical n)

def prompt (T : TensorBlocks.Table) (p : Nat):=
  emit (WordAudit.Clock.Agenda.Selector.headerAt (header T)) p

def depth (T : TensorBlocks.Table):=
  WordAudit.Foreign.Weave.width (WordAudit.Clock.Agenda.Selector.headerAt (header T))

structure Posted (T : TensorBlocks.Table) (inp : Input F P) (sc : Scalars P) (s : Sheet F P)
    (name : Nat→Nat) (U : FiveStore.Store F) (Z : Tape F) (B : File b)
    (limit top : Nat) (Q : Slots) (V : Store) (M : Nat→Int) (D₀ : Nat→Nat) (m K : Nat)
    (L R : Nat→Nat) (A : Virtual.Feed.Map) : Prop where
  post : Weak T inp sc s name U Z B limit top Q V M D₀ m K
  flags : Flags B.main (physical inp.n) s.line.desk
  active : Present B.main (physical inp.n) (axes s)
  mark : Marker.Stored B.main s.line
  hist : History B sc inp s V M m Q.origin
  decoded : ∀i∈axes s,Decode.Data B.main s.line name i
  names : A.name=name
  origin : A.origin=Q.origin
  tags : Virtual.StateOf B V M m (highRows inp) (highWidth inp) K L R (rows (baseAt T inp.n) (physical inp.n))
  quoted : Quoted sc inp s A B (digits inp) m (highRows inp) (highWidth inp) K
    (baseAt T inp.n) (physical inp.n) V M L R
  slots : Virtual.Feed.Slots B.main (physical inp.n) m s A
  loaded : Register B m (rows (baseAt T inp.n) (physical inp.n)) (rows (baseAt T inp.n) (physical inp.n))
  blk : atReg B.env .blk 0
  dig : atReg B.env .dig 0

theorem postAt (prim : PrimedWeak T inp sc s name S X H n top Q V M D₀ m K)
    (num:index σ 19=physical inp.n) (st:index σ 20=baseAt T inp.n)
    (max:Small b (8*K)) (room:Room b 8 1 16 (highWidth inp))
    (size:Small b (rows (baseAt T inp.n) (physical inp.n))) (lo:m≤baseAt T inp.n)
    (inc:n≤limit) (fit:Small b limit)
    (front tail:List Code) (ok:Small b (front.length+17)):
    ∃G u L R A,Run C I (front++Virtual.Feed.script front.length++tail)
      (atPC σ H front.length) (.step (atPC σ G (front.length+18))) u ∧
      u≤quoteBill m (baseAt T inp.n) (physical inp.n) ∧
      Posted T inp sc s name S X G limit top Q V M D₀ m K L R A ∧
      Virtual.Feed.keep H.main G.main ∧ G.aux .gram=H.aux .gram:=by
  have sm:=prim.ready.constants.space
  have r:=prim.post
  have bound (i : Nat) (mi:i∈axes s):name i<physical inp.n:=
    Nat.lt_of_lt_of_le (r.model.lt _ mi) r.small
  obtain ⟨G,u,L,R,A,run,pay,nm,o,tab,quoted,hist,slots,reg,fr,aux,a,bk⟩:=
    Virtual.Feed.serve (C:=C) (I:=I) r.en prim.hist prim.flags prim.active prim.mark bound prim.decoded
      max room r.bank.store prim.ready.hit sm num st size lo front tail ok
  have w:=r.afterQuotes sm tab.store fr
  have full : Weak T inp sc s name S X G limit top Q V M D₀ m K:=
    ⟨r.en,raiseDir (T:=T) (u:=inp) (s:=s) r.dir inc fit,r.model,r.small,r.archive,r.narrow,w.bank,w.rows,w.live⟩
  have h:=fr 8 (sm.down (by decide)) (by decide)
  have surf : Surface H.main G.main:=
    ⟨fun p e=>fr p (sm.down (by omega)) (by omega),
      fun j _ i=>fr 13 (sm.down (by decide)) (by decide) i j,fun j _ _ _=>h j⟩
  have copy (i : Nat) (mi:i∈axes s) : Decode.Data G.main s.line name i:=
    ⟨(h _ _).trans (prim.decoded _ mi).inv,(h _ _).trans (prim.decoded _ mi).fwd,
      (h _ _).trans (prim.decoded _ mi).row⟩
  refine ⟨G,u,L,R,A,run,pay,⟨full,surf.flags prim.flags,fun _ mi=>(h _ _).trans (prim.active _ mi),
    fun _ mi=>(h _ _).trans (prim.mark _ mi),hist,copy,nm,o,tab,quoted,slots,reg,?_,?_⟩,fr,aux⟩
  · unfold atReg;rw [a];exact prim.ready.blk
  unfold atReg;rw [bk];exact prim.ready.dig

#print axioms postAt

end Grow
end Flow
end WordRAM.Native.Consult.Track
