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

/-- Restored at a direct edit exit. The next snapshot and saved count are
not needed until another discovery is about to run. -/
structure Standing (H : File b) (sc : Scalars P) (inp : Input F P) (s : Sheet F P)
    (V : Store) (M : Nat→Int) (m d : Nat) : Prop where
  prior : ∃(z : Sheet F P) (buf : Nat→Nat→Int) (base : Nat) (tag ctr : Nat→Nat),
    Ready sc inp z ∧ WordOrbit.Raw.Stable z.book s ∧ WordOrbit.Raw.LowBank sc (grand inp) z.book buf ∧
    Centers.Assembled sc inp z s buf V M (digits inp) m base tag ctr ∧
    Bias.Account.Rise.Layout H z s base d tag ctr
  focus : Focused sc inp s V M (digits inp) m d
  ledger : Ledger H sc inp s V M (digits inp) m []

theorem stillIdle (no : arc s.line i j≠.fuse)
    (sl : WordOrbit.raw (target s i j).line l=.idle) : WordOrbit.raw s.line l=.idle:=by
  change WordOrbit.raw (s.line.joining i j) l=.idle at sl
  cases eq:arc s.line i j with
  | fuse=>contradiction
  | scrub d r=>
    rw [acting (rev:=false) (l:=d) (c:=r) eq] at sl
    exact sl
  | swing d r=>
    rw [acting (rev:=true) (l:=d) (c:=r) eq] at sl
    change WordOrbit.raw ⟨s.line.desk.swing d r,s.line.mark,s.line.pool⟩ l=.idle at sl
    unfold WordOrbit.raw at sl ⊢
    simp only [Desk.swing,Book.reorient] at sl
    split at sl <;> grind only

theorem resumeData (hist : History B sc inp s V M m d) (en : Enabled T sc inp s)
    (meet : s.line.desk.meet=some (i,j)) (no : arc s.line i j≠.fuse)
    (tr : Debit rd D₁ (target s i j) E₅ .edit)
    (sz : Small b (physical inp.n)) (sm : Small b 66)
    (up : m≤γ) (ext : Centers.Intact V M m V' M')
    (ledger : Ledger E₄ sc inp (target s i j) V' M' (digits inp) γ [])
    (shield : Bias.Account.Rise.Shield s B E₄) :
    Standing E₄ sc inp (target s i j) V' M' γ d:=by
  have stay:=stays meet no
  obtain ⟨z,u,w,x,y,a,r,bank,maps,p⟩:=hist.prior
  have lay:=(Bias.Account.Rise.preserved en sz sm shield hist.photo.toArchive p).2
  have live : ∀l∈axes (target s i j),l∈axes s:=by rw [stay.axesEq];exact fun _ m=>m
  refine ⟨⟨z,u,w,x,y,a,r.advanceStep tr,bank,⟨maps.fixed.keep ext up,?_,?_⟩,
    lay.anchor,lay.focus,?_,?_,?_⟩,?_,ledger⟩
  · intro l ml sl;rw [stay.book];exact ext.label up (maps.raw _ (live _ ml) (stillIdle no sl))
  · intro l ml sl k mk e;rw [stay.book]
    exact (maps.group _ (live _ ml) (stillIdle no sl) _ mk e).keep ext up
  · exact fun _ m sl=>lay.price _ (live _ m) (stillIdle no sl)
  · exact fun _ m sl=>lay.paired _ (live _ m) (stillIdle no sl)
  · exact fun _ m=>lay.tip _ (live _ m)
  have f:=hist.focus
  obtain ⟨k,l,v,c⟩:=f.value
  refine ⟨by have:=f.live;omega,k,?_,(ext _ f.live).1.trans v,?_⟩
  · unfold WordClockMin.o;rw [stay.wallet,(ext _ f.live).2];exact l
  rw [stay.left];exact c

#print axioms resumeData
end Grow
end Flow
end WordRAM.Native.Consult.Track
