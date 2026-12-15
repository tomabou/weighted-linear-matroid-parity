import WordGiftPaid
import WordFieldBirthLoop
import WordFieldBirthProvider
import WordHighPhoto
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

abbrev digits (u : Input F P) := desc (highWidth u) (grand u)

/-- Entry invariant at a signed tick *before* the rotor's direct edit.
None of the post-birth high labels is supplied here. -/
structure History (H : File b) (sc : Scalars P) (inp : Input F P) (s : Sheet F P)
    (V : Store) (M : Nat→Int) (m d : Nat) : Prop where
  prior : ∃(z : Sheet F P) (buf : Nat→Nat→Int) (base : Nat) (tag ctr : Nat→Nat),
    Ready sc inp z ∧ WordOrbit.Raw.Stable z.book s ∧ WordOrbit.Raw.LowBank sc (grand inp) z.book buf ∧
    Centers.Assembled sc inp z s buf V M (digits inp) m base tag ctr ∧ Bias.Account.Rise.Layout H z s base d tag ctr
  focus : Focused sc inp s V M (digits inp) m d
  ledger : Ledger H sc inp s V M (digits inp) m []
  photo : Taken H.main s (physical inp.n)
  head : get H.main .gram 13 0 5=m

theorem History.move (hist : History H sc inp s V M m d)
    (sm : Small b 66)
    (high : ∀j,Small b j→j≠8→∀x y,get B.main .gram j x y=get H.main .gram j x y) :
    History B sc inp s V M m d:=by
  have h:=high 13 (sm.down (by decide)) (by decide)
  have q:=high 28 (sm.down (by decide)) (by decide)
  have r:=hist.photo
  have u:=hist.ledger
  refine ⟨?_,hist.focus,⟨?_,?_⟩,⟨⟨?_,?_,?_,?_⟩,?_⟩,(h _ _).trans hist.head⟩
  · obtain ⟨z,u,base,t,c,a,k,b,p,w⟩:=hist.prior
    exact ⟨z,u,base,t,c,a,k,b,p,(h _ _).trans w.anchor,(h _ _).trans w.focus,
      fun i mi s=>(h _ _).trans (w.price i mi s),fun i mi s y=>(h _ _).trans (w.paired i mi s y),
      fun i mi y=>(h _ _).trans (w.tip i mi y)⟩
  · intro i a z;unfold Bias.Account.Seen;rw [h,h];exact u.send _ a z
  · intro k mk;unfold Bias.Account.Seen;rw [h];exact u.price _ mk
  · exact fun i m=>(q _ _).trans (r.plus _ m)
  · exact fun i m=>(q _ _).trans (r.idle _ m)
  · exact fun i m=>(q _ _).trans (r.mark _ m)
  · exact fun i m j a e=>(q _ _).trans (r.prev _ m j a e)
  exact fun i m=>(q _ _).trans (r.present _ m)

theorem History.step (hist : History B sc inp s V M m d)
    (st : Stayed s s') (tr : Debit rd D₁ s' E₅ .edit)
    (en : Enabled T sc inp s) (sm : Small b 66) (size : Small b (physical inp.n))
    (cover : WordRoll.Covers (digits inp) (grand inp)) (roles : Flags B.main (physical inp.n) s'.line.desk) :
    Provider B sc inp s s' V M (digits inp) m ∧
    Ledger B sc inp s' V M (digits inp) m (WordOrbit.Raw.birth s s') ∧
    Focused sc inp s' V M (digits inp) m d:=by
  have f : Focused sc inp s' V M (digits inp) m d:=by
    obtain ⟨k,p,g,b⟩:=hist.focus.value
    refine ⟨hist.focus.live,k,?_,g,?_⟩
    · unfold WordClockMin.o;rw [st.wallet];exact p
    rw [st.left];exact b
  obtain ⟨z,u,base,t,c,a₀,u₁,u₂,u₃,lay⟩:=hist.prior
  refine ⟨Bias.Account.Rise.provider en a₀ u₁ u₂ u₃
    (fun i p=>(hist.ledger.send i p (by simp)).1) tr f cover hist.photo.toArchive lay
    roles.rows roles.role (Nat.le_refl _) (fun _ _=>⟨rfl,rfl⟩) sm size,⟨?_,?_⟩,f⟩
  · intro i pos no
    have old:i∈WordOrbit.Raw.plus s:=by
      by_contra ne
      exact no (List.mem_filter.mpr ⟨(WordOrbit.Raw.membership tr.after).mpr pos,decide_eq_true ne⟩)
    rw [WordOrbit.Raw.stableKey tr old]
    exact hist.ledger.send i ((WordOrbit.Raw.membership rd).mp old) (by simp)
  rw [st.book]
  exact hist.ledger.price

#print axioms History.step

end Grow
end Flow
end WordRAM.Native.Consult.Track
