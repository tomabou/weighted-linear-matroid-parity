import WordGiftSlide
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

def closeCmd : List Code :=
  [.compute false .outer (.reg .blocks),.compute false .blocks ownerExpr,.compute false .tj (.reg .ti),
    .execute false postCmd,.compute false .blocks (.reg .outer)]

structure Persist (H G : File b) : Prop where
  same : ∀ z : Reg, z ≠ .terms → z ≠ .ti → z ≠ .tj → z ≠ .outer → G.env z=H.env z
  aux : G.aux=H.aux
  data : ∀a,a≠.gram→G.main a=H.main a
  pages : ∀k,Small b k→∀p,Small b p→k≠8 ∨ (p≠4 ∧ p≠19 ∧ (p<15∨17<p)) →
    ∀i,get G.main .gram k p i=get H.main .gram k p i

theorem Persist.refl : Persist H H:=⟨fun _ _ _ _ _=>rfl,rfl,fun _ _=>rfl,fun _ _ _ _ _ _=>rfl⟩

theorem closeTurn (loc : Lines b p closeCmd prog) (g : Flags H.main N A₀)
    (st : Stage H G N i (A₀.s.entry i)) (m : Relay.Live G.main N (A₀.s.reorient i))
    (hi : i<N) (mi : i∈A₀.shelf.axes) (send : A₀.s.g.role i=.plus) (l : Nat) :
    ∃J t,Run C I prog (atPC σ G p) (.step (atPC σ J (p+5))) t ∧ t≤100+N*(turn false).rate ∧
      Persist H J ∧ Flags J.main N (A₀.swing i l):=by
  have cap : Small b (p+5):=loc.cap
  let t:=(G.env .blocks).val
  have c:=st.fixed
  have e₀:=compAt (C:=C) (I:=I) (σ:=σ) (H:=G) (r:=.outer) (pc:=p)
    (cap.down (by omega)) (loc.line 0 (by change 0<5;decide)) (.reg .blocks) (G.env .blocks).property
  let A:=WordBootGate.save G .outer t
  have a : atReg A.env .outer t:=ownEnv G .outer (G.env .blocks).property
  have c₁ : Const A.env:=⟨c.one,c.neg,c.space⟩
  have rows : tracks A.main 0 N (number A₀):=by
    intro j mj
    exact (st.source.gr 8 (c.space.down (by decide)) _ (c.space.down (by decide)) (by decide) j).trans
      (g.rows j mj)
  obtain ⟨u,ev,fee⟩:=ownerAt c₁ rows st.who mi hi
  have sk:=nat_fits (g.active.room i send)
  have e₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.blocks) (pc:=p+1)
    (cap.down (by omega)) (loc.line 1 (by change 1<5;decide)) ev sk
  let B:=WordBootGate.save A .blocks (A₀.s.g.block i+1:Nat)
  have e₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.tj) (pc:=p+2)
    (cap.down (by omega)) (loc.line 2 (by change 2<5;decide))
    (var_read (show atReg B.env .ti i from st.who)) st.who.fit
  let D:=WordBootGate.save B .tj i
  have c₂ : Const D.env:=⟨c.one,c.neg,c.space⟩
  have dup : atReg D.env .tj i:=ownEnv B .tj st.who.fit
  have blk : atReg D.env .blocks (A₀.s.g.block i+1:Nat):=ownEnv A .blocks sk
  obtain ⟨o,z,v,go,bill,fr,save,flags⟩:=post g c₂ st.len blk st.who dup st.source m l
  have e₃:=execHere (C:=C) (I:=I) (σ:=σ) (H:=D) (p:=p+3)
    (cap.down (by omega)) (loc.line 3 (by change 3<5;decide)) go
  let L:={D with main:=z}
  have e₄:=compAt (C:=C) (I:=I) (σ:=σ) (H:=L) (r:=.blocks) (pc:=p+4)
    (cap.down (by omega)) (loc.line 4 (by change 4<5;decide))
    (var_read (show atReg L.env .outer t from a)) a.fit
  have hu : Tint.load ownerExpr≤22:=by decide
  refine ⟨WordBootGate.save L .blocks t,_,.more e₀ (.more e₁ (.more e₂ (.more e₃ (.one e₄)))),
    by omega,⟨?_,st.aux,?_,?_⟩,flags⟩
  · intro r rt ri rj ro
    rw [←st.same r rt ri rj]
    by_cases rb : r=.blocks
    · subst r;exact Subtype.ext (ownEnv L .blocks a.fit)
    simp only [L,D,B,A,WordBootGate.save,WordRAM.bind,ite_eq_right rj,
      ite_eq_right ro,ite_eq_right rb]
  · intro k ne;exact (save.other k ne).trans ((fr.other k ne).trans (st.source.other k ne))
  intro k sk p sp off y
  exact (save.gr k sk p sp y (by omega)).trans ((fr.gr k sk p sp (by omega) _).trans
    (st.source.gr k sk p sp (by omega) _))


def rotate (r : Reg) (resume : Nat) :=
  openCmd r++closeCmd++[Code.ordinary (.jump resume)]

def rotateFee (N : Nat) :=201+N*149+N*(turn false).rate

variable {resume : Nat}

theorem rotated (loc : Lines b p (rotate B₀ resume) prog)
    (g : Flags H.main N A₀) (c : Const H.env) (len : index σ 1=N)
    (smallN : Small b N) (h : atReg H.env B₀ i) (clear : B₀≠.terms)
    (send : A₀.s.g.role i=.plus)
    (small : ∀x,A₀.s.g.role x=.plus→x∈A₀.shelf.axes ∧ x<N) (l : Nat) :
    ∃J t,Run C I prog (atPC σ H p) (.step (atPC σ J resume)) t ∧ t≤rotateFee N ∧
      Persist H J ∧ Flags J.main N (A₀.swing i l):=by
  obtain ⟨a,z⟩:=Sweep.split loc
  obtain ⟨x,y⟩:=Sweep.split a
  obtain ⟨G,u,go,f₁,st,m⟩:=openTurn (C:=C) (I:=I) x g c len smallN h clear send small
  obtain ⟨J,t,v,f₂,safe,flags⟩:=closeTurn (σ:=σ) (C:=C) (I:=I)
    (p:=p+4) y g st m (small i send).2 (small i send).1 send l
  have cap : Small b (p+10):=loc.cap
  have last:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=J) (pc:=p+9) (dest:=resume)
    (cap.down (by omega)) (z.line 0 (by change 0<1;decide))
  exact ⟨J,_,go.append (v.append (.one last)),by unfold rotateFee;omega,safe,flags⟩

#print axioms rotated
end Flow
end WordRAM.Native.Consult.Track
