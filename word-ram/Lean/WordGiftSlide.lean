import WordGiftTurn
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

open WordBootGate (save)

variable {v₀ : Int} {cmd : Cmd}

theorem execHere {p q : Nat} (room : Small b p)
    (entry : prog.getD p (.ordinary .abort) = .execute false cmd) (run : Exec H.main H.env cmd Y q) :
    Tick C I prog (atPC σ H p) (.step (atPC σ {H with main:=Y} (p+1))) (q+1) := by
  unfold Tick Native.fetch atPC
  rw [show (Ordinary.go σ p).pc.val=p from idx_eq room,entry]
  have m : onward (Ordinary.go σ p) (H.save false Y)=.step (atPC σ {H with main:=Y} (p+1)):=by
    simp [onward,File.save,Ordinary.go,Ordinary.next,atPC,idx_eq room]
  unfold atPC at m
  rw [←m];exact Do.execute (lane:=false) run

def ownerExpr := fetch8 0 (.reg .ti)
def gateExpr := fetch8 19 ownerExpr
def openCmd (r : Reg) : List Code :=
  [.capture .terms (.reg 1),.compute false .ti (.reg r),.compute false .tj gateExpr,
    .execute false Relay.shift]

structure Stage (H G : File b) (N i j : Nat) : Prop where
  len : atReg G.env .terms N
  who : atReg G.env .ti i
  gate : atReg G.env .tj j
  same : ∀ z : Reg, z ≠ .terms → z ≠ .ti → z ≠ .tj → G.env z = H.env z
  aux : G.aux=H.aux
  fixed : Const G.env
  source : Chrono.Frame H.main G.main 8 4

theorem ownerAt (c : Const ρ)
    (rows : tracks Y 0 N (number A₀)) (h : atReg ρ .ti i) (live : i∈A₀.shelf.axes) (hi : i<N) :
    Reads Y ρ ownerExpr (A₀.s.g.block i+1:Nat):=by
  have v:=fetch8Read (Y:=Y) c (Reads.reg h) (k:=0) (by decide)
  rw [rows i hi,number,ite_eq_left live] at v
  exact v

theorem openTurn (loc : Lines b p (openCmd B₀) prog)
    (g : Flags H.main N A₀) (c : Const H.env) (len : index σ 1=N)
    (smallN : Small b N) (h : atReg H.env B₀ i) (clear : B₀≠.terms)
    (send : A₀.s.g.role i=.plus)
    (small : ∀x,A₀.s.g.role x=.plus→x∈A₀.shelf.axes ∧ x<N) :
    ∃G t,Run C I prog (atPC σ H p) (.step (atPC σ G (p+4))) t ∧ t≤100+N*149 ∧
      Stage H G N i (A₀.s.entry i) ∧ Relay.Live G.main N (A₀.s.reorient i):=by
  have cap : Small b (p+4):=loc.cap
  obtain ⟨mi,hi⟩:=small i send
  let L:=WordBootGate.save H .terms N
  have f₀:=captureAt (σ:=σ) (H:=H) (C:=C) (I:=I) (dst:=.terms) (a:=.reg 1) (pc:=p)
    (cap.down (by omega)) (loc.line 0 (by change 0<4;decide))
  rw [show labelAt σ (.reg 1)=N from len] at f₀
  have si : atReg L.env B₀ i:=by simp only [L,atReg,WordBootGate.save,WordRAM.bind,ite_eq_right clear];exact h
  have f₁:=compAt (σ:=σ) (H:=L) (C:=C) (I:=I) (r:=.ti) (pc:=p+1)
    (cap.down (by omega)) (loc.line 1 (by change 1<4;decide)) (var_read si) si.fit
  let B:=WordBootGate.save L .ti i
  have t : atReg B.env .ti i:=ownEnv L _ h.fit
  have c' : Const B.env:=⟨c.one,c.neg,c.space⟩
  have read:=fetch8Read (Y:=B.main) c' (ownerAt (Y:=B.main) c' g.rows t mi hi) (k:=19) (by decide)
  have key : get B.main .gram 8 19 (A₀.s.g.block i+1)=A₀.s.entry i:=g.gate i send
  rw [key] at read
  have paid : Fits b (A₀.s.entry i):=by rw [←key];exact Subtype.property _
  obtain ⟨u,v,bill⟩:=read
  have f₂:=compAt (σ:=σ) (H:=B) (C:=C) (I:=I) (r:=.tj) (pc:=p+2)
    (cap.down (by omega)) (loc.line 2 (by change 2<4;decide)) v paid
  let D:=WordBootGate.save B .tj (A₀.s.entry i)
  have a : atReg D.env .terms N:=ownEnv H .terms (nat_fits smallN)
  have c₁ : Const D.env:=⟨c.one,c.neg,c.space⟩
  have e : atReg D.env .tj (A₀.s.entry i):=ownEnv B _ paid
  obtain ⟨y,go,frame,rel⟩:=slide g c₁ a t e hi send small
  have f₃:=execHere (σ:=σ) (H:=D) (C:=C) (I:=I) (p:=p+3)
    (cap.down (by omega)) (loc.line 3 (by change 3<4;decide)) go
  have limit : Tint.load (fetch8 19 ownerExpr)≤80:=by decide
  refine ⟨{D with main:=y},_,.more f₀ (.more f₁ (.more f₂ (.one f₃))),by omega,
    ⟨a,t,e,?_,rfl,c₁,frame⟩,rel⟩
  intro r rt ri rj
  simp only [D,B,L,WordBootGate.save,WordRAM.bind,ite_eq_right rt,ite_eq_right ri,ite_eq_right rj]

#print axioms openTurn
end Flow
end WordRAM.Native.Consult.Track
