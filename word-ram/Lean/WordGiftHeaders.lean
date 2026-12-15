import WordGiftPool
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

open WordBootCursor (write write_read write_other)
open Reentry (ReadyFile)

def headers : List Code :=
  [.ordinary (.mov (.reg 19) (.reg 1)),.lit .labels 1,.lit .scale (-1),.lit .blk 0,.lit .dig 0,
    .compute false .hit (.load .gram (lit 13) .zero (lit 5))]

theorem moveN (s : index σ 1=N) (room : Small b p)
    (entry : prog.getD p (.ordinary .abort) = .ordinary (.mov (.reg 19) (.reg 1))) :
    Tick C I prog (atPC σ H p) (.step (atPC (WordBootCursor.write σ 19 N) H (p+1))) 1:=by
  have a : σ.ix (idx b 1)=idx b N:=by
    have fit : Small b N:=s ▸ (σ.ix (idx b 1)).isLt
    exact Fin.ext (s.trans (idx_eq fit).symm)
  apply WordBootAuxCPU.inst room entry (R:=.step _)
  unfold Ordinary.dispatch si socket Ordinary.next Ordinary.go WordBootCursor.write
  simp only [idx_eq room,a,idx_eq (show Small b N from s ▸ (σ.ix (idx b 1)).isLt)]

theorem copied (d : Display C x X σ n) (s : index σ 1=N) (room : Small b 66) :
    Display C x X (WordBootCursor.write σ 19 N) n:=by
  refine ⟨?_,d.data,d.out,?_⟩
  · intro i si q
    have ne : i≠19:=by rintro rfl;unfold StencilQuiet.Fixed at q;omega
    exact (write_other σ N (room.down (by decide : 19≤66)) si ne).trans (d.fixed i si q)
  intro i lt
  by_cases ne:i=19
  · subst i
    have fit : Small b N:=s ▸ (σ.ix (idx b 1)).isLt
    exact (write_read σ 19 fit).trans_le (by rw [←s];exact d.low 1 (by decide))
  exact (write_other σ N (room.down (by decide : 19≤66)) (room.down (by omega)) ne).trans_le (d.low _ lt)

theorem reload (site : Lines b p headers prog)
    (room : Small b 66) (s : index σ 1=N) (head : get H.main .gram 13 0 5=m)
    (tb : TripleTable H V M m R w K) :
    ∃B t,Run C I prog (atPC σ H p) (.step (atPC (WordBootCursor.write σ 19 N) B (p+6))) t ∧ t≤50 ∧
      ReadyFile B m ∧ TripleTable B V M m R w K ∧ B.main=H.main:=by
  have cap : Small b (p+6):=site.cap
  have e₀:=moveN (C:=C) (I:=I) (H:=H) (p:=p) s (cap.down (by omega))
    (site.line 0 (by change 0<6;decide))
  let τ:=WordBootCursor.write σ 19 N
  have one : Fits b 1:=room.down (by decide)
  have neg : Fits b (-1):=room.down (by decide)
  have zero : Fits b 0:=room.down (by decide)
  have e₁:=litAt (σ:=τ) (H:=H) (C:=C) (I:=I) (dst:=.labels) (pc:=p+1)
    (cap.down (by omega)) (site.line 1 (by change 1<6;decide)) one
  let J:=WordBootGate.save H .labels 1
  have e₂:=litAt (σ:=τ) (H:=J) (C:=C) (I:=I) (dst:=.scale) (pc:=p+2)
    (cap.down (by omega)) (site.line 2 (by change 2<6;decide)) neg
  let L:=WordBootGate.save J .scale (-1)
  have e₃:=litAt (σ:=τ) (H:=L) (C:=C) (I:=I) (dst:=.blk) (pc:=p+3)
    (cap.down (by omega)) (site.line 3 (by change 3<6;decide)) zero
  let A:=WordBootGate.save L .blk 0
  have e₄:=litAt (σ:=τ) (H:=A) (C:=C) (I:=I) (dst:=.dig) (pc:=p+4)
    (cap.down (by omega)) (site.line 4 (by change 4<6;decide)) zero
  let D:=WordBootGate.save A .dig 0
  have c : Const D.env:=⟨ownEnv H .labels one,ownEnv J .scale neg,room⟩
  have lit : Eval D.main D.env (.load .gram (lit 13) .zero (lit 5)) m 40:=by
    rw [←head];exact .load (c.literal _ (by decide)) .zero (c.literal _ (by decide))
  have sz : Fits b m:=by rw [←head];exact Subtype.property _
  have e₅:=compAt (σ:=τ) (H:=D) (C:=C) (I:=I) (r:=.hit) (pc:=p+5)
    (cap.down (by omega)) (site.line 5 (by change 5<6;decide)) lit sz
  refine ⟨WordBootGate.save D .hit m,_,.more e₀ (.more e₁ (.more e₂ (.more e₃ (.more e₄ (.one e₅))))),
    by decide,⟨ownEnv D .hit sz,ownEnv L .blk zero,ownEnv A .dig zero,⟨c.one,c.neg,room⟩⟩,
    ⟨tb.br,tb.bw,tb.aux,tb.main,tb.norm,tb.size⟩,rfl⟩

#print axioms reload

end Grow
end Flow
end WordRAM.Native.Consult.Track
