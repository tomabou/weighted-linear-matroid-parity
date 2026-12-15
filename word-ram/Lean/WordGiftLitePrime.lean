import WordGiftLiteEarn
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


theorem Surface.postWeak (h : Surface H.main G.main) (flags : Flags G.main (physical inp.n) s.line.desk)
    (r : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (tab : TripleTable G V M m (highRows inp) (highWidth inp) K) :
    Weak T inp sc s name S X G n top Q V M D₀ m K:=by
  have k:=r.bank.ordered
  have j:=r.bank.mask
  have g:=h.retain
  exact ⟨r.en,r.dir,r.model,r.small,r.archive,r.narrow,
    ⟨tab,r.bank.keys,(h.read 1 (by decide) _).trans r.bank.saved,
      ⟨fun _ mi=>(g 14 (by decide) _ _).trans (k.left _ mi),
       fun _ mi=>(g 14 (by decide) _ _).trans (k.right _ mi),
       fun _ mi=>(g 14 (by decide) _ _).trans (k.keys _ mi),
       (g 5 (by decide) _ _).trans k.count⟩,
      ⟨fun _ mi=>(g 2 (by decide) _ _).trans (j.first _ mi),
       fun _ mi=>(g 2 (by decide) _ _).trans (j.last _ mi),
       fun _ mi _ mj=>(g 7 (by decide) _ _).trans (j.bits _ mi _ mj)⟩⟩,
    flags.rows,flags.active⟩


structure PrimedWeak (T : TensorBlocks.Table) (inp : Input F P) (sc : Scalars P) (s : Sheet F P)
    (name : Nat→Nat) (U : FiveStore.Store F) (Z : Tape F) (B : File b)
    (limit top : Nat) (Q : Slots) (V : Store) (M : Nat→Int) (D₀ : Nat→Nat) (m K : Nat) : Prop where
  post : Weak T inp sc s name U Z B limit top Q V M D₀ m K
  ready : ReadyFile B m
  flags : Flags B.main (physical inp.n) s.line.desk
  active : Present B.main (physical inp.n) (axes s)
  mark : Marker.Stored B.main s.line
  hist : History B sc inp s V M m Q.origin
  decoded : ∀i∈axes s,Decode.Data B.main s.line name i


theorem prepareAtWeak (site : Lines b q (prepare T q) prog)
    (en : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (disp : Display C x X σ n) (bf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (cfg : ReadyFile H m) (roles : Flags H.main (physical inp.n) s.line.desk)
    (mark : Marker.Stored H.main s.line) (live : Standing H sc inp s V M m Q.origin)
    (head : Small b (header T+5)) :
    ∃τ G t,Run C I prog (atPC σ H q) (.step (atPC τ G (q+37))) t ∧
      t≤77+1481*physical inp.n ∧ Display C x X τ n ∧
      (∀k,k≤4→∀i,get G.main .gram 13 i k=get H.main .gram 13 i k) ∧
      PrimedWeak T inp sc s name S X G n top Q V M D₀ m K:=by
  have sm:=cfg.constants.space
  have cover:=(WordOrbit.Packed.high en.en.legal en.en.reached).2
  have idx : index σ 1=physical inp.n:=
    (disp.fixed _ (sm.down (by decide)) (.inl (by decide))).trans bf.live.factors.dim
  obtain ⟨first,tail⟩:=Sweep.split site
  obtain ⟨second,last⟩:=Sweep.split tail
  obtain ⟨L,u,run,fee,w,h,vis,snap,aux,same⟩:=stepFile (C:=C) (I:=I) first cfg idx roles mark cover
  have sv:=w.surface sm
  have flags:=sv.flags roles
  have ctx:=live.move (B:=L) w
  have hist:History L sc inp s V M m Q.origin:=⟨ctx.prior,ctx.focus,ctx.ledger,snap,h⟩
  obtain ⟨η,path,dt,start⟩:=Sweep.ready (I:=I) (H:=L) (p:=q+3) second
    (sm.down (by decide)) en.dir.hi en.dir.cap head bf disp
  have c : Const L.env:=⟨by unfold atReg;rw [same _ (by decide)];exact cfg.constants.one,
    by unfold atReg;rw [same _ (by decide)];exact cfg.constants.neg,sm⟩
  have loc:Decode.Placed b (q+25) prog:=⟨last.cap,last.line⟩
  obtain ⟨τ,G,cost,jump,rate,progress,finish⟩:=Decode.scan (I:=I) loc en.dir dt
    en.model.toIndexed start vis c
  have surf:=sv.trans (scanned progress.same sm)
  have keep (r : Reg) (a₁:r≠.outer) (a₂:r≠.inner) (a₃:r≠.seen) (a₄:r≠.terms):
      G.env r=H.env r:=(progress.fresh _ a₁ a₂ a₃).trans (same _ a₄)
  have tab : TripleTable G V M m (highRows inp) (highWidth inp) K:=by
    have tb:=en.bank.store
    refine ⟨?_,?_,by rw [progress.aux,aux];exact tb.aux,?_,tb.norm,tb.size⟩
    · unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact tb.br
    · unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact tb.bw
    intro i mi
    unfold get;rw [progress.same.other _ (by decide),w.other _ (by decide)];exact tb.main _ mi
  have posts:=surf.flags roles
  refine ⟨τ,G,_,run.append (path.append jump),by omega,finish,
    fun k l i=>(away progress.same 13 (sm.down (by decide)) (by decide) i k).trans (w.high k l i),
    surf.postWeak posts en tab,
    ⟨?_,?_,?_,progress.const⟩,posts,progress.active,
    fun i mi=>(surf.keep 18 (by decide) (by decide) (by decide) _).trans (mark _ mi),
    hist.move sm (away progress.same),fun i mi=>progress.partials i (cover i mi) mi⟩
  · unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact cfg.hit
  · unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact cfg.blk
  unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact cfg.dig


#print axioms prepareAtWeak
end Grow
end Flow
end WordRAM.Native.Consult.Track
