import WordGiftNeck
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


def included (e : Expr) := notE (Tint.eq (fetch8 5 (fetch8 0 e)) (fetch8 6 (fetch8 0 e)))
def parent (e : Expr) := fetch8 4 (fetch8 0 e)
def step := iteE (included (parent (.reg .old))) (parent (.reg .old)) (.reg .old)
def first := iteE (included (.reg .blk)) (.reg .blk) (.reg .hit)
def loop := Expr.test (.reg .inner) first step
def scan := Expr.fold .inner .old (.reg .terms) loop

theorem member (v : Double.Valid N g A) (d : Double.Forest h N g)
    (a : Const ρ) (m : i∈g.desk.shelf.axes) (z : Reads h ρ E i) :
    Reads h ρ (included E) (bit (Chrono.touched g i)):=by
  have l:=v.scope _ m
  obtain ⟨s,t,u⟩:=d.read i l m
  have r:=fetch8Read a z (k:=0) (by decide)
  rw [d.rows i l] at r
  let L:=get h .gram 8 5 (Chrono.block g i)
  let R:=get h .gram 8 6 (Chrono.block g i)
  have sl : Small b L.toNat:=by
    have p : Fits b L:=Subtype.property _
    change 0≤L at s
    unfold Fits at p;unfold Small;omega
  have sr : Small b R.toNat:=by
    have p : Fits b R:=Subtype.property _
    change 0≤R at t
    unfold Fits at p;unfold Small;omega
  have ll:=fetch8Read a r (k:=5) (by decide)
  have rr:=fetch8Read a r (k:=6) (by decide)
  rw [←Int.toNat_of_nonneg s] at ll
  rw [←Int.toNat_of_nonneg t] at rr
  have q:=Reads.neg a (Reads.equal a ll rr sl sr)
  have target : (!decide (L.toNat=R.toNat))=Chrono.touched g i:=by
    apply Bool.eq_iff_iff.mpr
    change (L≠R ↔ _) at u
    change 0≤L at s;change 0≤R at t
    simp only [Chrono.touched,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,m,
      true_and,←u]
    omega
  rw [←target]
  exact q

theorem previous (v : Double.Valid N g A) (d : Double.Forest h N g)
    (live : Relay.Live h N g.desk.s) (a : Const ρ)
    (s : g.desk.s.g.role i=.plus) (z : Reads h ρ E i)
    (pr : g.desk.s.prev (g.desk.s.g.block i)=some j) : Reads h ρ (parent E) j:=by
  have sp:=live.room _ s
  have e:=live.toTable.read sp
  change get h .gram 8 4 (g.desk.s.g.block i+1)=(Relay.parent h (g.desk.s.g.block i):Int) at e
  rw [live.valid _ s,pr] at e
  have m:=v.live _ s
  have q:=fetch8Read a z (k:=0) (by decide)
  rw [d.rows i (v.scope i m),Chrono.block,ite_eq_left m] at q
  have res:=fetch8Read a q (k:=4) (by decide)
  rw [e] at res; exact res

theorem Flight.plus (tree : Fork A i j g.fork) (p : Flight g l d) :
    g.desk.s.g.role l=.plus ∧ g.desk.s.g.block l∈Chrono.keys g :=by
  cases p with
  | start=>exact ⟨tree.root.1,tree.root.2.1⟩
  | up _ s inside=>exact ⟨s,inside⟩

theorem advance (v : Double.Valid N g A) (tree : Fork A i j g.fork)
    (stem : g.desk.s.before g.fork=some r)
    (u : Double.Forest h N g) (live : Relay.Live h N g.desk.s) (a : Const ρ)
    (p : Flight g l d) (src : atReg ρ .old l) :
    ∃x,Flight g x (d-1) ∧ Reads h ρ step x:=by
  cases p with
  | start=>
    have st : g.fork.parent g.desk.s.g.block A.prev=some r:=by rw [v.prev];exact stem
    have up : g.desk.s.prev (g.desk.s.g.block g.fork.neck)=some r:=by
      rw [←v.prev,tree.root.2.2,st]
    have pp:=previous v u live a tree.root.1 (.reg src) up
    obtain ⟨pos,_,off⟩:=tree.incoming st
    have q:=member v u a (v.live _ pos) pp
    have no : Chrono.touched g r=false:=by simp [Chrono.touched,Chrono.keys,off]
    rw [no] at q
    exact ⟨_,.start,q.yes (.reg src)⟩
  | up p pos _ pr=>
    have pp:=previous v u live a pos (.reg src) pr
    obtain ⟨pos',inside⟩:=p.plus tree
    have q:=member v u a (v.live _ pos') pp
    have yes : Chrono.touched g _=true:=decide_eq_true ⟨v.live _ pos',inside⟩
    rw [yes] at q
    exact ⟨_,p,q.no (by decide) pp⟩


theorem traverse (v : Double.Valid N g A) (tree : Fork A i j g.fork)
    (stem : g.desk.s.before g.fork=some r)
    (u : Double.Forest h N g) (live : Relay.Live h N g.desk.s) (a : Const ρ)
    (len : atReg ρ .terms N) (le : atReg ρ .blk i) (ri : atReg ρ .hit j) :
    ∃e,Eval h ρ scan g.fork.neck e ∧ e≤4+500*N:=by
  have fee : Tint.load loop ≤497:=by decide
  have start:=ParitySenderTrack.finish tree.left
  have on:=v.live _ start
  have size:=v.scope _ on
  have bound : ∀d,d<N→∃x k t,Flight g x k ∧ d+k<N ∧
      Iter h ρ .inner .old loop (d+1) x t ∧ t≤1+500*(d+1):=by
    intro d ld
    induction d with
    | zero=>
      let θ:=bind2 ρ .inner .old 0 0
      have c : Const θ:=⟨saved a.one (by decide) (by decide),
        saved a.neg (by decide) (by decide),a.space⟩
      have sr : Small b 0:=len.small.down (by omega)
      have fz : Fits b 0:=a.fits (by decide)
      have ct : atReg θ .inner 0:=counter sr (by decide)
      have l' : atReg θ .blk i:=saved le (by decide) (by decide)
      have r' : atReg θ .hit j:=saved ri (by decide) (by decide)
      obtain ⟨k,lt,p⟩:=(choose v tree).1
      have val : Reads h θ loop (pick g i j):=by
        apply (Reads.reg ct).yes
        apply (member v u c on (.reg l')).ite
        · intro yes;rw [pick,ite_eq_left yes];exact .reg l'
        intro no;rw [pick,no,ite_eq_right (by decide : ¬ false=true)];exact .reg r'
      obtain ⟨_,e,rate⟩:=val
      exact ⟨_,_,_,p,by omega,.step .start sr fz e,by omega⟩
    | succ d ih=>
      obtain ⟨x,k,t,p,lim,e,rate⟩:=ih (by omega)
      let θ:=bind2 ρ .inner .old (d+1) x
      have c : Const θ:=⟨saved a.one (by decide) (by decide),
        saved a.neg (by decide) (by decide),a.space⟩
      have sr : Small b (d+1):=len.small.down (by omega)
      have sx : Small b x:=len.small.down (Nat.le_of_lt (v.scope x (v.live _ (p.plus tree).1)))
      have ct : atReg θ .inner (d+1:Nat):=counter sr (by decide)
      have src : atReg θ .old x:=accumulator sx
      obtain ⟨y,p',q⟩:=advance v tree stem u live c p src
      have val : Reads h θ loop y:=(Reads.reg ct).no (by omega) q
      obtain ⟨_,e',rate'⟩:=val
      exact ⟨_,_,_,p',by omega,.step e sr sx e',by omega⟩
  obtain ⟨x,k,t,p,lim,e,rate⟩:=bound (N-1) (by omega)
  rw [show N-1+1=N by omega] at e rate
  rw [show k=0 by omega] at p
  cases p
  exact ⟨_,.fold (var_read len) e,by omega⟩

#print axioms traverse

end Neck
end Flow
end WordRAM.Native.Consult.Track
