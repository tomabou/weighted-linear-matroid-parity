import WordGiftFlight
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


open WordBootGate (save)

def setup : List Code :=
  [.capture .terms (.reg 1),.compute false .inner (.reg .blocks),.compute false .outer (.reg .width),
   .compute false .blocks (.reg .blk),.compute false .width (.reg .hit),.execute false Chamber.prepare,
   .compute false .blocks (.reg .inner),.compute false .width (.reg .outer)]

structure Armed (H G : File b) (N : Nat) (g : Birth F P) (i j : Nat) : Prop where
  const : Const G.env
  len : atReg G.env .terms N
  left : atReg G.env .blk i
  right : atReg G.env .hit j
  data : Chamber.Prepared H.main G.main N g
  wire : Entry.Wired G.main g.desk.s
  aux : G.aux=H.aux
  blocks : G.env .blocks=H.env .blocks
  width : G.env .width=H.env .width

theorem mount (v : Double.Valid N g A) (tree : Fork A i j g.fork)
    (flags : Flags H.main N g.desk) (c : Const H.env)
    (len : index σ 1=N) (room : Small b (N+1))
    (le : atReg H.env .blk i) (ri : atReg H.env .hit j)
    (site : Lines b p setup prog) :
    ∃G t, Run C I prog (atPC σ H p) (.step (atPC σ G (p+8))) t ∧
      t≤148+500*N ∧ Armed H G N g i j:=by
  have cap : Small b (p+8):=site.cap
  let J:=WordBootGate.save H .terms N
  have e₀:=captureAt (σ:=σ) (H:=H) (C:=C) (I:=I) (dst:=.terms) (a:=.reg 1) (pc:=p)
    (cap.down (by omega)) (site.line 0 (by change 0<8;decide))
  rw [show labelAt σ (.reg 1)=N from len] at e₀
  let L:=WordBootGate.save J .inner (H.env .blocks)
  have e₁:=compAt (σ:=σ) (H:=J) (C:=C) (I:=I) (r:=.inner) (pc:=p+1)
    (cap.down (by omega)) (site.line 1 (by change 1<8;decide))
    (.reg .blocks) (J.env .blocks).property
  let B:=WordBootGate.save L .outer (H.env .width)
  have e₂:=compAt (σ:=σ) (H:=L) (C:=C) (I:=I) (r:=.outer) (pc:=p+2)
    (cap.down (by omega)) (site.line 2 (by change 2<8;decide))
    (.reg .width) (L.env .width).property
  let Z:=WordBootGate.save B .blocks i
  have e₃:=compAt (σ:=σ) (H:=B) (C:=C) (I:=I) (r:=.blocks) (pc:=p+3)
    (cap.down (by omega)) (site.line 3 (by change 3<8;decide))
    (var_read (show atReg B.env .blk i from le)) le.fit
  let R:=WordBootGate.save Z .width j
  have e₄:=compAt (σ:=σ) (H:=Z) (C:=C) (I:=I) (r:=.width) (pc:=p+4)
    (cap.down (by omega)) (site.line 4 (by change 4<8;decide))
    (var_read (show atReg Z.env .hit j from ri)) ri.fit
  have cn : Const R.env:=⟨c.one,c.neg,c.space⟩
  have nd : atReg R.env .terms N:=ownEnv H .terms (nat_fits (room.down (Nat.le_succ N)))
  have first : atReg R.env .blocks i:=ownEnv B .blocks le.fit
  have second : atReg R.env .width j:=ownEnv Z .width ri.fit
  obtain ⟨y,z,w⟩:=Chamber.setup v tree flags.active flags.rows flags.role cn nd room first second
  let U:={R with main:=y}
  have e₅:=execHere (C:=C) (I:=I) (σ:=σ) (H:=R) (p:=p+5)
    (cap.down (by omega)) (site.line 5 (by change 5<8;decide)) z
  have a : atReg U.env .inner (H.env .blocks):=ownEnv J .inner (H.env .blocks).property
  let V:=WordBootGate.save U .blocks (H.env .blocks)
  have e₆:=compAt (σ:=σ) (H:=U) (C:=C) (I:=I) (r:=.blocks) (pc:=p+6)
    (cap.down (by omega)) (site.line 6 (by change 6<8;decide)) (var_read a) a.fit
  have d : atReg V.env .outer (H.env .width):=ownEnv L .outer (H.env .width).property
  let W:=WordBootGate.save V .width (H.env .width)
  have e₇:=compAt (σ:=σ) (H:=V) (C:=C) (I:=I) (r:=.width) (pc:=p+7)
    (cap.down (by omega)) (site.line 7 (by change 7<8;decide)) (var_read d) d.fit
  refine ⟨W,_,.more e₀ (.more e₁ (.more e₂ (.more e₃ (.more e₄ (.more e₅ (.more e₆ (.one e₇))))))),
    by omega,⟨⟨c.one,c.neg,c.space⟩,nd,le,ri,w,?_,rfl,
      Subtype.ext (ownEnv U .blocks a.fit),Subtype.ext (ownEnv V .width d.fit)⟩⟩
  intro k pk
  exact (w.same _ (c.space.down (by decide : 8≤66)) _ (c.space.down (by decide : 19≤66))
    (by decide) _).trans (flags.gate _ pk)


#print axioms mount
open Ingest (inc)
def markE:=Expr.test (.load .gram (lit 8) (lit 0) (.reg .seen)) (.reg .hit) (inc .seen)
def vacantE:=Expr.fold .seen .hit (.reg .terms) markE

theorem vacant (a:Const ρ) (len:atReg ρ .terms N) (v:Double.Forest h N g)
    (cover:∀i∈g.desk.shelf.axes,i<N) :
    ∃q,Eval h ρ vacantE (Desk.spare g.desk.shelf.axes) q ∧ q≤4+34*N:=by
  have aux (n:Nat) (ln:n≤N) :
      ∃q j:Nat,Iter h ρ .seen .hit markE n j q ∧ q≤1+34*n ∧ j≤n ∧
        (∀i∈g.desk.shelf.axes,i<n→i<j) ∧ (j=0 ∨ ∃i∈g.desk.shelf.axes,j=i+1):=by
    induction n with
    | zero=>exact ⟨_,0,.start,by omega,by omega,fun _ _ l=>by omega,.inl rfl⟩
    | succ n ih=>
      obtain ⟨q,j,p,f,s,m,d⟩:=ih (by omega)
      let e:=bind2 ρ .seen .hit n j
      have sn:=len.small.down (Nat.le_of_lt ln)
      have sj:=sn.down s
      have cn:Const e:=⟨saved a.one (by decide) (by decide),saved a.neg (by decide) (by decide),a.space⟩
      have atN:atReg e .seen n:=counter sn (by decide)
      have atJ:atReg e .hit j:=accumulator (nat_fits sj)
      have ev:=Eval.load (a:=.gram) (cn.literal (h:=h) (8:Nat) (by decide))
        (cn.literal (0:Nat) (by decide)) (var_read atN)
      rw [v.rows n ln,Chrono.block] at ev
      by_cases on:n∈g.desk.shelf.axes
      · rw [ite_eq_left on] at ev
        refine ⟨_,n+1,.step p sn (nat_fits sj) (.no ev (by omega)
          (Ingest.Const.incAt cn _ atN (len.small.down ln))),?_,Nat.le_refl _,fun _ _ l=>l,.inr ⟨n,on,rfl⟩⟩
        omega
      rw [ite_eq_right on] at ev
      refine ⟨_,j,.step p sn (nat_fits sj) (.yes ev (var_read atJ)),?_,by omega,?_,d⟩
      · omega
      intro i mi l
      exact m _ mi (by have : i≠n:=fun eq=>on (eq ▸ mi);omega)
  obtain ⟨q,j,p,f,_,m,d⟩:=aux _ (Nat.le_refl _)
  have bound:=WordOrbit.Packed.spare (fun _ mi=>m _ mi (cover _ mi))
  have eq:j=Desk.spare g.desk.shelf.axes:=by
    rcases d with rfl|⟨i,mi,rfl⟩
    · omega
    have:=Desk.spareGt mi;omega
  rw [eq] at p
  exact ⟨_,.fold (var_read len) p,by omega⟩



#print axioms vacant
end Neck
end Flow
end WordRAM.Native.Consult.Track
