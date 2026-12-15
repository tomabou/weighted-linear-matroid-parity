import WordGiftBoth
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


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

open WordBootGate (save)
variable {W : File b}
def endTest := Tint.eq (.reg .inner) (.reg .outer)
def walk (pc p ret : Nat) : List Code:=
  [.branch endTest .zero (pc+2),.ordinary (.jump ret),
   .branch (sense .inner) .zero (pc+4),.ordinary (.jump p),
   .compute false .inner (moreE .inner),.ordinary (.jump pc)]

def costWalk:=Tint.load endTest + Tint.load (sense .inner) + 21

structure Visit (H G : File b) (N i : Nat) : Prop where
  main : G.main=H.main
  aux : G.aux=H.aux
  same : ∀z : Reg,z≠.terms→z≠.inner→z≠.outer→G.env z=H.env z
  pos : atReg G.env .inner i
  lim : atReg G.env .outer N
  fixed : Const G.env


theorem Visit.hold (h : Visit H G N i) (s : Hold G J):Visit H J N i:=
  ⟨s.main.trans h.main,s.aux.trans h.aux,
    fun z k a d=>(s.same _ k).trans (h.same _ k a d),takeReg s h.pos (by decide),
    takeReg s h.lim (by decide),s.keep h.fixed⟩

theorem Visit.bump (h : Visit H G N i) (lt : i<N) (sn:Small b N):
    Visit H (WordBootGate.save G .inner (↑(i+1:Nat))) N (i+1):=by
  refine ⟨h.main,h.aux,fun z u v w=>?_,ownEnv _ _ (nat_fits (sn.down lt)),h.lim,
    h.fixed.one,h.fixed.neg,h.fixed.space⟩
  simp only [WordBootGate.save,bind,ite_eq_right v,h.same _ u v w]

theorem test (C : Codec F f) (I : InputROM b f) (σ : State b f)
    (v : Visit H G N i) (sn : Small b N) (hi : i≤N)
    (site : Lines b pc (walk pc p ret) prog) :
    ∃t,Run C I prog (atPC σ G pc)
      (.step (atPC σ G (if i=N then ret else pc+2))) t ∧ t≤Tint.load endTest + 6:=by
  have sub : Lines b pc [.branch endTest .zero (pc+2),.ordinary (.jump ret)] prog:=by
    exact (Sweep.split (b:=b) (prog:=prog) (p:=pc)
      (a:=[.branch endTest .zero (pc+2),.ordinary (.jump ret)])
      (z:=[.branch (sense .inner) .zero (pc+4),.ordinary (.jump p),
        .compute false .inner (moreE .inner),.ordinary (.jump pc)]) site).1
  have a : Ask G endTest (if decide (i≠N) then 0 else 1):=by
    intro J f₀
    have vi:=v.hold f₀
    have e:=Reads.equal (h:=J.main) vi.fixed (Reads.reg vi.pos) (Reads.reg vi.lim) (sn.down hi) sn
    by_cases l:i=N <;> simpa [bit,l,endTest] using e
  simpa only [decide_eq_true_eq,ne_eq,ite_not] using
    (face (C:=C) (I:=I) (σ:=σ) sub a ⟨rfl,rfl,fun _ _=>rfl⟩)

theorem nextCell (C : Codec F f) (I : InputROM b f) (σ : State b f)
    (v : Visit H G N i) (sn : Small b N) (lt : i<N)
    (site : Lines b pc (walk pc p ret) prog) :
    ∃B t,Run C I prog (atPC σ G (pc+4)) (.step (atPC σ B pc)) t ∧
      t≤8 ∧ Visit H B N (i+1):=by
  have cap:Small b (pc+6):=site.cap
  obtain ⟨k,y,w⟩:=shifted (Y:=G.main) v.fixed v.pos (sn.down lt)
  have q:=compAt (C:=C) (I:=I) (σ:=σ)
    (cap.down (show pc+4≤pc+6 by omega))
    (site.line 4 (by change 4<6;decide)) y (nat_fits (sn.down lt))
  have j:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=WordBootGate.save G .inner ↑(i+1:Nat)) (dest:=pc)
    (cap.down (show pc+5≤pc+6 by omega)) (site.line 5 (by change 5<6;decide))
  have e : Tint.load (moreE .inner)=3:=by decide
  rw [e] at w
  exact ⟨_,_,.more q (.one j),by omega,v.bump lt sn⟩

theorem selectDonor (C : Codec F f) (I : InputROM b f) (σ : State b f)
    (en : Enabled T sc inp s) (r : Nat)
    (v : Double.Valid N (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (d : Double.Forest H.main N (event s.line i j r))
    (mk : Marker.Stored H.main s.line) (z : Visit H G N k) (lt:k<N)
    (sn : Small b N) (site : Lines b pc (walk pc p ret) prog) :
    ∃t,Run C I prog (atPC σ G (pc+2))
      (.step (atPC σ G (if k∈priceAt s.line i j then p else pc+4))) t ∧
      t≤Tint.load (sense .inner)+6:=by
  have sub : Lines b (pc+2) [.branch (sense .inner) .zero (pc+4),.ordinary (.jump p)] prog:=by
    have cap : Small b (pc+6):=site.cap
    refine ⟨cap.down (show pc+2+2≤pc+6 by omega),?_⟩
    intro j h
    change j<2 at h
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact site.line 2 (by change 2<6;decide)
    exact site.line 3 (by change 3<6;decide)
  have a : Ask G (sense .inner) (if decide (k∉priceAt s.line i j) then 0 else 1):=by
    intro J f₀
    have vi:=z.hold f₀
    have e:=Fuse.read en r v d mk vi.fixed vi.pos lt sn
    rw [vi.main]
    by_cases l:k∈priceAt s.line i j <;> simpa [bit,l] using e
  simpa only [decide_eq_true_eq,show (k∉priceAt s.line i j) = (¬k∈priceAt s.line i j) from rfl,ite_not] using
    (face (C:=C) (I:=I) (σ:=σ) sub a ⟨rfl,rfl,fun _ _=>rfl⟩)

#print axioms selectDonor

end Fuse
end Flow
end WordRAM.Native.Consult.Track

