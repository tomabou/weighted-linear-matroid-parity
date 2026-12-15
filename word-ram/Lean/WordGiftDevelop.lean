import WordGiftSnapshot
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

theorem Standing.move (hist : Standing H sc inp s V M m d)
    (view : View H.main B.main) : Standing B sc inp s V M m d:=by
  have h:=view.high
  have u:=hist.ledger
  refine ⟨?_,hist.focus,⟨?_,?_⟩⟩
  · obtain ⟨z,u,base,t,c,a,k,b,p,w⟩:=hist.prior
    exact ⟨z,u,base,t,c,a,k,b,p,(h 3 (by decide) _).trans w.anchor,(h 1 (by decide) _).trans w.focus,
      fun i mi s=>(h 0 (by decide) _).trans (w.price i mi s),
      fun i mi s y=>(h 3 (by decide) _).trans (w.paired i mi s y),
      fun i mi y=>(h 4 (by decide) _).trans (w.tip i mi y)⟩
  · intro i a z;unfold Bias.Account.Seen;rw [h 1 (by decide),h 2 (by decide)];exact u.send _ a z
  intro k mk;unfold Bias.Account.Seen;rw [h 0 (by decide)];exact u.price _ mk

theorem stepFile (site : Lines b q programAt prog) (cfg : ReadyFile H m)
    (len : index σ 1=N) (roles : Flags H.main N s.line.desk) (mark : Marker.Stored H.main s.line)
    (coverage : ∀i∈axes s,i<N) :
    ∃G t,Run C I prog (atPC σ H q) (.step (atPC σ G (q+3))) t ∧
      t≤70+1251*N ∧ View H.main G.main ∧ get G.main .gram 13 0 5=m ∧
      Present G.main N (axes s) ∧ Taken G.main s N ∧
      G.aux=H.aux ∧ (∀r,r≠.terms→G.env r=H.env r):=by
  have cap : Small b (q+3):=site.cap
  let B:=WordBootGate.save H .terms N
  have e₀:=captureAt (σ:=σ) (H:=H) (C:=C) (I:=I) (dst:=.terms) (a:=.reg 1) (pc:=q)
    (cap.down (by omega)) (site.line 0 (by change 0<3;decide))
  rw [show labelAt σ (.reg 1)=N from len] at e₀
  have size : Small b N:=len ▸ (σ.ix (idx b 1)).isLt
  have n : atReg B.env .terms N:=ownEnv H .terms (nat_fits size)
  have c:=cfg.constants
  have cb : Const B.env:=⟨c.one,c.neg,c.space⟩
  have reg : ReadyFile B m:=⟨cfg.hit,cfg.blk,cfg.dig,cb⟩
  obtain ⟨y,ex,view,head,pres⟩:=expose reg n roles.rows
  have e₁:=execHere (σ:=σ) (H:=B) (C:=C) (I:=I) (p:=q+1)
    (cap.down (by omega)) (site.line 1 (by change 1<3;decide)) ex
  let L:={B with main:=y}
  have flags := preserveFlags roles (h₁:=y) (fun j l ne=>view.active j (by omega) ne)
  have marks : Marker.Stored y s.line:=fun i m=>
    (view.active 18 (by decide) (by decide) _).trans (mark _ m)
  have op : Native.fetch prog (Ordinary.go σ (q+2))=.execute false photograph:=by
    unfold Native.fetch
    rw [show (Ordinary.go σ (q+2)).pc.val=q+2 from idx_eq (cap.down (by omega))]
    exact site.line 2 (by change 2<3;decide)
  obtain ⟨u,r,shot,fee,off,taken⟩:=Photo.full (file:=L) (codec:=C) (I:=I)
    (x:=s) cb n flags.rows pres coverage flags.role marks flags.active op
  have eq : Ordinary.next (Ordinary.go σ (q+2))=Ordinary.go σ (q+3):=by
    simp only [Ordinary.next,Ordinary.go,idx_eq (show Small b (q+2) from cap.down (by omega))]
  rw [eq] at shot
  refine ⟨{L with main:=u},_,.more e₀ (.more e₁ shot),by omega,view.lift off c.space,
    (off.gr 13 (c.space.down (by decide)) 0 small_zero (by decide) 5).trans head,
    fun i mi=>(off.gr 8 (c.space.down (by decide)) 3 (c.space.down (by decide)) (by decide) _).trans (pres i mi),
    taken,rfl,?_⟩
  intro r ne
  simp only [L,B,WordBootGate.save,WordRAM.bind,ite_eq_right ne]

#print axioms stepFile

end Grow
end Flow
end WordRAM.Native.Consult.Track
