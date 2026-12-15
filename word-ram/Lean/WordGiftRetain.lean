import WordGiftRefresh
import WordAliasWrite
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

theorem registry (tag : WordRAM.Alias.Registry Y L₀ R₀ N m)
    (l : Y₀ .label=Y .label) (r : Y₀ .coeff=Y .coeff) :
    WordRAM.Alias.Registry Y₀ L₀ R₀ N m:=by
  refine ⟨tag.slots,?_,?_,?_⟩
  · intro i p q;unfold get;rw [l];exact tag.flags i p q
  · intro i p q;unfold get;rw [l];exact tag.left i p q
  intro i p q;unfold get;rw [r];exact tag.right i p q

theorem stableTags (tag : Virtual.StateOf H V M m R w K L₀ R₀ N)
    (h : Hold H G) (d : Persist G J) :
    Virtual.StateOf J V M m R w K L₀ R₀ N:=by
  have eq : J.aux=H.aux:=d.aux.trans h.aux
  have same (a : Bank) (na : a≠.gram) : J.main a=H.main a:=by rw [d.data _ na,h.main]
  have regs (z : Reg) (x : z ≠ .terms) (y : z ≠ .ti) (t : z ≠ .tj) (l : z ≠ .outer) :
      J.env z=H.env z:=by rw [d.same _ x y t l,h.same _ x]
  have g:=tag.store
  refine ⟨⟨?_,?_,by rw [eq];exact g.aux,?_,g.norm,g.size⟩,
    registry tag.tags (same _ (by decide)) (same _ (by decide)),by rw [eq];exact tag.aux⟩
  · unfold atReg;rw [regs _ (by decide) (by decide) (by decide) (by decide)];exact g.br
  · unfold atReg;rw [regs _ (by decide) (by decide) (by decide) (by decide)];exact g.bw
  intro i hi;unfold get;rw [same _ (by decide)];exact g.main _ hi

open Sweep

theorem prepared (r : FrameIn T inp sc s name S X H n top Q V M D₀ m K)
    (d : Display C x X σ n)
    (buf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (pin : Roots H s name X n s.line.desk.meet)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (wire : Entry.Wired H.main s.line.desk.s)
    (tags : Virtual.StateOf H V M m (highRows inp) (highWidth inp) K L₀ R₀ N)
    (site : Sweep.Bound T b p prog) (pos : σ.pc.val=p) (room : Small b 66) (head : Small b (header T+5)) :
    ∃τ G t,Run C I prog ⟨σ,H⟩ (.step (atPC τ G (p+43))) t ∧
      t≤548+309*physical inp.n+409*s.book.cs.length ∧
      Prepared T inp sc s name S X H G n top Q V M D₀ m K i j ∧ Display C x X τ n ∧
      Virtual.StateOf G V M m (highRows inp) (highWidth inp) K L₀ R₀ N:=by
  obtain ⟨L,a,z,mark,u,roots,mk,_,c⟩:=signed (I:=I) r d buf pin site.first pos room (head.down (by omega))
  obtain ⟨η,y,d',st⟩:=Sweep.ready (I:=I) (H:=L) site.cursor (room.down (by decide)) r.dir.hi r.dir.cap head buf d
  obtain ⟨τ,A,k,v,cost,w,t⟩:=Prescan.scan (I:=I) site.scan r.dir d' r.model.toIndexed st z.rows c
  obtain ⟨fr,h,b₁,b₂⟩:=sustain z roots mk w room
  obtain ⟨G,q,last,le,g,kv,names⟩:=unpacked (I:=I) (C:=C) (σ:=Ordinary.go τ (p+38))
    fr meet same h b₁ b₂ site.last (idx_eq site.scan.room) room
  have sameGo : atPC (Ordinary.go τ (p+38)) G (p+38+5)=atPC τ G (p+43):=rfl
  rw [sameGo] at last
  have pages : Sweep.Preserved H G:=by
    intro e se f sf ne x
    rw [kv.main,w.same.gr _ se _ sf (by omega),mark.gr _ se _ sf (by omega)]
  have aux : G.aux=H.aux:=kv.aux.trans (w.aux.trans u)
  have other (k : Bank) (ne : k ≠ .gram) : G.main k=H.main k:=by
    rw [kv.main,w.same.other k ne,mark.other k ne]
  refine ⟨τ,G,_,a.append (y.append (v.append last)),by omega,
    ⟨g,names,by rw [kv.main];exact b₁,by rw [kv.main];exact b₂,
      Sweep.connected pages wire room,aux,pages⟩,t,g.bank.store,?_,by rw [aux];exact tags.aux⟩
  exact registry tags.tags (other _ (by decide)) (other _ (by decide))

#print axioms prepared
#print axioms stableTags
end Flow
end WordRAM.Native.Consult.Track
