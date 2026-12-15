import WordGiftCarried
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

theorem restored (a : Start prog inp (pack x Z pc) n) (sn : Small b n) (room : Small b 66)
    (C : Codec F f) (resume : Nat) :
    Display C x Z (lower b C (pack x Z resume)) n:=by
  have eq (i : Nat) (hi : Small b i) : index (lower b C (pack x Z resume)) i=Z.ix i:=by
    have sz : Small b (Z.ix i):=sn.down (a.moves.2 i)
    change (idx b (Z.ix (idx b i).val)).val=Z.ix i
    rw [idx_eq hi,idx_eq sz]
  refine ⟨fun i hi _=>eq i hi,rfl,rfl,?_⟩
  intro i hi;rw [eq _ (room.down (by omega))];exact a.moves.2 _

structure NextOn (T : TensorBlocks.Table) (inp : Input F P) (sc : Scalars P) (s : Sheet F P)
    (name : Nat→Nat) (U : FiveStore.Store F) (Z : Tape F) (B : File b)
    (limit top : Nat) (V : Store) (M : Nat→Int) (m K : Nat)
    (C : Codec F f) (x : Ctrl F P) (prog : List Code) (resume : Nat) (L₀ R₀ : Nat→Nat) (N : Nat) : Prop where
  fresh : Enabled T sc inp s
  archive : kept (directory T inp.n) (physical inp.n) inp Z
  narrow : 27≤Z.ix (header T+1)
  small : top≤physical inp.n
  field : Model s.line name top U
  pane : Directory b limit (directory T inp.n) (physical inp.n) Z s.line name
  headerGood : Buffer T U (physical inp.n) (width inp.n) (directory T inp.n) Z
  tags : Virtual.StateOf B V M m (highRows inp) (highWidth inp) K L₀ R₀ N
  roles : Flags B.main (physical inp.n) s.line.desk
  start : Start prog inp (pack x Z resume) limit
  display : Display C x Z (lower b C (pack x Z resume)) limit


theorem resumeRank (z : Prepared a.tab inp sc s name S X H G n top Q V M D₀ m K i j)
    (tags : Virtual.StateOf G V M m (highRows inp) (highWidth inp) K L₀ R₀ N)
    (role : Tint.Model H.main (physical inp.n) s.line.desk)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (direct : arc s.line i j ≠ .fuse)
    (rank : Rank a ex prog inp (s.line.joining i j) name x X Z S U G J top limit t)
    (loc : Lines b (ex.edit .rank) (renew (ex.edit .rank) resume) prog)
    (fit : Small b limit) (low : resume≤limit) (C : Codec F f) (I : InputROM b f) :
    ∃B cost,Run C I prog (state C J (pack x Z (ex.edit .rank)))
      (.step (state C B (pack x Z resume))) cost ∧ cost≤45+rotateFee (physical inp.n) ∧
      Persist J B ∧
      NextOn a.tab inp sc (target s i j) name U Z B limit top V M m K C x prog resume L₀ R₀ N ∧
      (Latent sc inp s V M m i j → ∃Q',Q'.origin=Q.origin ∧
        FrameIn a.tab inp sc (target s i j) name U Z B limit top Q' V M D₀ m K):=by
  have room:=z.act.const.space
  have d:=restored rank.start fit room C resume
  have len : index (lower b C (pack x Z resume)) 1=physical inp.n:=
    (d.fixed _ (room.down (by decide)) (.inl (by decide))).trans rank.buf.live.factors.dim
  have cap : Small b (physical inp.n):=by rw [←rank.buf.live.factors.dim];exact fit.down (rank.start.moves.2 1)
  obtain ⟨B,cost,run,fee,st,flags⟩:=refresh (C:=C) (I:=I) z role meet same direct rank.hold cap loc len
  have keep:=stableTags tags rank.hold st
  have nxt : s.line.next=some (s.line.joining i j):=by
    simp only [Frontline.next,meet,ite_eq_left same]
  have fresh:=(changed z.live.en nxt).1
  refine ⟨B,cost,run,fee,st,⟨fresh,rank.archive,z.live.narrow.trans rank.high,z.live.small,rank.model,rank.dir,rank.buf,keep,flags,
    Track.startAt rank.start (Nat.le_refl _) low,d⟩,?_⟩
  intro supply
  obtain ⟨Q',eq,pad⟩:=moved z rank.hold st (stays meet direct) (swingTags z.live meet same direct supply) keep.store
  exact ⟨_,eq,fresh,rank.dir,rank.model,z.live.small,rank.archive,z.live.narrow.trans rank.high,pad,flags.rows,flags.active⟩

#print axioms resumeRank
end Flow
end WordRAM.Native.Consult.Track
