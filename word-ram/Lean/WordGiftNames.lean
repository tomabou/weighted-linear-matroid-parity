import WordGiftMount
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

namespace Neck
open WordOrbit.Stamp (Birth)
open WordOrbit.Stamp.Arm
variable {g : Birth F P} {A : Units g.desk.s.g Nat} {xx yy : List Nat}
  {h : Mem b}



def gateE := fetch8 19 (fetch8 0 (.reg .old))
def stemE := parent (.reg .old)
def leaderE := fetch8 0 (iteE (included (.reg .blk)) (.reg .old) (.reg .hit))

theorem hooks (v : Double.Valid N g A) (tree : Fork A i j g.fork)
    (stem : g.desk.s.before g.fork=some r)
    (a : Const ρ) (u : Double.Forest h N g) (live : Relay.Live h N g.desk.s)
    (wire : Entry.Wired h g.desk.s) (who : atReg ρ .old g.fork.neck) :
    Reads h ρ gateE (g.desk.s.mouth g.fork) ∧
    Reads h ρ stemE r ∧ Small b (g.desk.s.mouth g.fork) ∧ r<N:=by
  have st : g.fork.parent g.desk.s.g.block A.prev=some r:=by rw [v.prev];exact stem
  have up : g.desk.s.prev (g.desk.s.g.block g.fork.neck)=some r:=by
    rw [←v.prev,tree.root.2.2,st]
  have m:=v.live _ tree.root.1
  have q:=fetch8Read (Y:=h) a (.reg who) (k:=0) (by decide)
  rw [u.rows _ (v.scope _ m),Chrono.block,ite_eq_left m] at q
  have e:=fetch8Read a q (k:=19) (by decide)
  have z : get h .gram 8 19 (g.desk.s.g.block g.fork.neck+1)=g.desk.s.mouth g.fork:=
    wire _ tree.root.1
  rw [z] at e
  exact ⟨e,previous v u live a tree.root.1 (.reg who) up,
    show Fits b (g.desk.s.mouth g.fork) by rw [←z];exact Subtype.property _,
    v.scope _ (v.live _ (tree.incoming st).1)⟩

theorem atLeader (v : Double.Valid N g A) (tree : Fork A i j g.fork)
    (a : Const ρ) (u : Double.Forest h N g) (live : Relay.Live h N g.desk.s)
    (who : atReg ρ .old g.fork.neck) (le : atReg ρ .blk i) (ri : atReg ρ .hit j) :
    Reads h ρ leaderE (g.desk.s.tipKey g.fork+1:Nat) ∧
    Small b (g.desk.s.tipKey g.fork+1):=by
  have t:=member v u a (v.live _ (ParitySenderTrack.finish tree.left)) (.reg le)
  have q : Reads h ρ (iteE (included (.reg .blk)) (.reg .old) (.reg .hit)) (leader g i j):=by
    apply t.ite
    · intro yes;rw [leader,ite_eq_left yes];exact .reg who
    intro no;rw [leader,no,ite_eq_right (by decide : ¬false=true)];exact .reg ri
  have pos : g.desk.s.g.role (leader g i j)=.plus:=by
    unfold leader;split
    · exact tree.root.1
    exact ParitySenderTrack.finish tree.right
  have m:=v.live _ pos
  have result:=fetch8Read a q (k:=0) (by decide)
  rw [u.rows _ (v.scope _ m),Chrono.block,ite_eq_left m] at result
  rw [(choose v tree).2]; exact ⟨result,live.room _ pos⟩

def obtainNames : List Code :=
  [.compute false .old scan,.compute false .seen gateE,.compute false .dig stemE,
   .compute false .ti leaderE,.compute false .tj vacantE]

structure Names (G : File b) (N : Nat) (g : Birth F P) (i j r : Nat) : Prop where
  const : Const G.env
  len : atReg G.env .terms N
  left : atReg G.env .blk i
  right : atReg G.env .hit j
  neck : atReg G.env .old g.fork.neck
  gate : atReg G.env .seen (g.desk.s.mouth g.fork)
  prev : atReg G.env .dig r
  key : atReg G.env .ti (g.desk.s.tipKey g.fork+1:Nat)
  fresh : atReg G.env .tj g.desk.vacant


theorem capture (v : Double.Valid N g A) (tree : Fork A i j g.fork)
    (stem : g.desk.s.before g.fork=some r)
    (armed : Armed H G N g i j) (site : Lines b p obtainNames prog) :
    ∃B t,Run C I prog (atPC σ G p) (.step (atPC σ B (p+5))) t ∧ t≤300+534*N ∧
      Names B N g i j r ∧ B.main=G.main ∧ B.aux=G.aux ∧ B.env .blocks=G.env .blocks ∧
      B.env .width=G.env .width:=by
  have cap : Small b (p+5):=site.cap
  have a:=armed.const
  have d:=armed.data
  have u:=d.forest
  have len:=armed.len
  have live:=d.live
  obtain ⟨t₀,r₀,k₀⟩:=traverse v tree stem u live a len armed.left armed.right
  have sn:=nat_fits (len.small.down (Nat.le_of_lt (v.scope _ (v.live _ tree.root.1))))
  have e₀:=compAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=.old) (pc:=p)
    (cap.down (by omega)) (site.line 0 (by change 0<5;decide)) r₀ sn
  let B:=WordBootGate.save G .old g.fork.neck
  have z : atReg B.env .old g.fork.neck:=ownEnv G .old sn
  have cb : Const B.env:=⟨a.one,a.neg,a.space⟩
  obtain ⟨⟨_,r₁,k₁⟩,_,sm,lt⟩:=hooks v tree stem cb u live armed.wire z
  have e₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.seen) (pc:=p+1)
    (cap.down (by omega)) (site.line 1 (by change 1<5;decide)) r₁ (nat_fits sm)
  let J:=WordBootGate.save B .seen (g.desk.s.mouth g.fork)
  have cj : Const J.env:=⟨a.one,a.neg,a.space⟩
  obtain ⟨_,⟨_,r₂,k₂⟩,_,_⟩:=hooks v tree stem cj u live armed.wire z
  have sr:=nat_fits (len.small.down (Nat.le_of_lt lt))
  have e₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=J) (r:=.dig) (pc:=p+2)
    (cap.down (by omega)) (site.line 2 (by change 2<5;decide)) r₂ sr
  let R:=WordBootGate.save J .dig r
  have cr : Const R.env:=⟨a.one,a.neg,a.space⟩
  obtain ⟨⟨_,r₃,k₃⟩,sk⟩:=atLeader v tree cr u live z armed.left armed.right
  have e₃:=compAt (C:=C) (I:=I) (σ:=σ) (H:=R) (r:=.ti) (pc:=p+3)
    (cap.down (by omega)) (site.line 3 (by change 3<5;decide)) r₃ (nat_fits sk)
  let D:=WordBootGate.save R .ti (g.desk.s.tipKey g.fork+1:Nat)
  have cd : Const D.env:=⟨a.one,a.neg,a.space⟩
  obtain ⟨_,r₄,k₄⟩:=vacant cd len u v.scope
  have sf:=nat_fits (len.small.down (WordOrbit.Packed.spare v.scope))
  have e₄:=compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.tj) (pc:=p+4)
    (cap.down (by omega)) (site.line 4 (by change 4<5;decide)) r₄ sf
  have cost : Tint.load gateE+Tint.load stemE+Tint.load leaderE≤280:=by decide
  exact ⟨WordBootGate.save D .tj g.desk.vacant,_,.more e₀ (.more e₁ (.more e₂ (.more e₃ (.one e₄)))),
    by omega,⟨⟨a.one,a.neg,a.space⟩,len,armed.left,armed.right,z,ownEnv B .seen (nat_fits sm),
      ownEnv J .dig sr,ownEnv R .ti (nat_fits sk),ownEnv D .tj sf⟩,rfl,rfl,rfl,rfl⟩

#print axioms capture
end Neck
end Flow
end WordRAM.Native.Consult.Track
