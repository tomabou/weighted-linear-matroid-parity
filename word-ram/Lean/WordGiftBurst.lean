import WordGiftStep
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

namespace Burst
open WordBootCursor (write write_read write_other bump addAt bump_read bump_other)
open WordBootAuxCPU (inst leAt)
open WordBootScanInit (movAt)
open Pane (address)
open WordBootGate (ownEnv)
open StencilCode
variable {c₀ : Bool} {h₀ : Mem b} {A : Units g.desk.s.g Nat}

def matchArm:=iteE (Tint.eq (.reg .inner) (moreE .outer)) .zero
    (Neck.included (fetch8 12 (.reg .inner)))

def cycle (pc ret : Nat):List Code:=
  [.ordinary (.le (.reg 11) (.reg 10) ret),
   .ordinary (.mov (.reg 15) (.reg 10)),
   .ordinary (.inc (.reg 15) (.reg 15)),
   .ordinary (.inc (.reg 15) (.reg 15)),
   .capture .inner (.ptr 15),
   .branch matchArm .zero (pc+7),
   .ordinary (.mov (.ptr 10) (.reg 14)),
   .ordinary (.mov (.reg 10) (.reg 15)),
   .ordinary (.inc (.reg 10) (.reg 10)),
   .ordinary (.jump pc)]

theorem gateStore (room : Small b pc)
    (entry : prog.getD pc (.ordinary .abort) = .ordinary (.mov (.ptr 10) (.reg 14)))
    (k : index σ 10=d) (v : index σ 14=l) :
    Tick C I prog (atPC σ H pc) (.step (atPC (WordBootCursor.write σ d l) H (pc+1))) 1:=by
  apply inst room entry (R:=.step _)
  have ptr : σ.ix (idx b 10)=idx b d:=by
    apply Fin.ext;rw [←k];exact (idx_eq (σ.ix (idx b 10)).isLt).symm
  simp only [Ordinary.dispatch,Ordinary.si,Ordinary.socket,Ordinary.next,Ordinary.go,WordBootCursor.write,idx_eq room,ptr]
  have a : (σ.ix (idx b 14)).val=l:=v
  rw [a]

theorem captured (p : index σ 15=d) : labelAt σ (.ptr 15)=index σ d:=by
  have u : σ.ix (idx b 15)=idx b d:=by
    apply Fin.ext;rw [←p];exact (idx_eq (σ.ix (idx b 15)).isLt).symm
  change (σ.ix (σ.ix (idx b 15))).val=_; rw [u];rfl

theorem gap (f : Const ρ) (n : atReg ρ .outer N) (k : atReg ρ .inner (N+1:Nat)) (sn:Small b (N+1)):
    Reads h₀ ρ matchArm 0:=by
  have e:=Reads.equal (h:=h₀) f (Reads.reg k) (shifted f n sn) sn sn
  simp only [bit,decide_true,ite_true] at e
  exact e.no (by decide) .zero


theorem real (f : Const ρ) (n : atReg ρ .outer N) (k : atReg ρ .inner z) (sn:Small b (N+1))
    (v : Double.Valid N g A) (d : Double.Forest h₀ N g)
    (m : i∈g.desk.shelf.axes) (sz:z<N)
    (hd : get h₀ .gram 8 12 z=i) :
    Reads h₀ ρ matchArm (bit (Chrono.touched g i)):=by
  have e:=Reads.equal (h:=h₀) f (Reads.reg k) (shifted f n sn) (sn.down (show z≤N+1 by omega)) sn
  simp only [bit,decide_eq_true_eq,ite_eq_right (show z≠N+1 by omega)] at e
  have vk:=fetch8Read (Y:=h₀) (k:=12) f (Reads.reg k) (by decide)
  rw [hd] at vk
  exact e.yes (Neck.member v d f m vk)

theorem applyIf (ld : Lines b pc (cycle pc ret) prog)
    (h : Reads H.main H.env matchArm (bit c₀))
    (k : index σ 10=d) (v : index σ 14=l) :
    ∃t,Run C I prog (atPC σ H (pc+5))
      (.step (atPC (if c₀ then WordBootCursor.write σ d l else σ) H (pc+7))) t ∧
      t≤Tint.load matchArm+6:=by
  have cap : Small b (pc+10):=ld.cap
  have ok:=cap.down (show pc+5≤pc+10 by omega)
  obtain ⟨c,e,q⟩:=h
  have z : Tick C I prog (atPC σ H (pc+5))
      (chosen (Ordinary.go σ (pc+5)) H (bit c₀) 0 (pc+7)) (c+1+4):=by
    unfold Tick Native.fetch atPC
    change Do C I (Ordinary.go σ (pc+5)) H (prog.getD (idx b (pc+5)).val _) _ _
    rw [idx_eq ok,ld.line 5 (by change 5<10;decide)]
    exact Do.branch (c:=c) (v:=1) e .zero
  cases c₀
  · have eq : chosen (Ordinary.go σ (pc+5)) H (bit false) 0 (pc+7)=
        .step (atPC σ H (pc+7)):=by simp [bit,chosen,atPC,Ordinary.go]
    rw [eq] at z;exact ⟨_,.one z,by omega⟩
  have eq : chosen (Ordinary.go σ (pc+5)) H (bit true) 0 (pc+7)=
      .step (atPC σ H (pc+6)):=by simp [bit,chosen,atPC,Ordinary.go,Ordinary.next,idx_eq ok]
  rw [eq] at z
  exact ⟨_,.more z (.one (gateStore (cap.down (show pc+6≤pc+10 by omega))
    (ld.line 6 (by change 6<10;decide)) k v)),by omega⟩

def retain (x:Nat):=x≠10 ∧ x≠15

structure Reroute (σ τ : State b f) (d l : Nat) (c : Bool) : Prop where
  cursor : index τ 10=d+3
  carry : index τ 15=d+2
  same : ∀z,Small b z→ retain z→z≠d→index τ z=index σ z
  post : index τ d=if c then l else index σ d
  data : τ.data=σ.data
  out : τ.out=σ.out

theorem single (loc : Lines b pc (cycle pc ret) prog)
    (k : index σ 10=d) (last : d<index σ 11) (v : index σ 14=l)
    (base : 42≤d) (st : Small b (d+3))
    (tag : index σ (d+2)=z)
    (h : Reads H.main (WordRAM.bind H.env .inner z) matchArm (bit c₀)):
    ∃τ t,Run C I prog (atPC σ H pc)
      (.step (atPC τ (WordBootGate.save H .inner z) pc)) t ∧
      t≤Tint.load matchArm+17 ∧ Reroute σ τ d l c₀:=by
  let A:=WordBootCursor.write σ 15 d
  let B:=WordBootCursor.write A 15 (d+1)
  let J:=WordBootCursor.write B 15 (d+2)
  let Y:=if c₀ then WordBootCursor.write J d l else J
  have cap:Small b (pc+10):=loc.cap
  have sz : Small b d:=st.down (by omega)
  have s₁ : Small b 15:=st.down (by omega)
  have s₂ : Small b 10:=s₁.down (by omega)
  have sl : Small b l:=by rw [←v];exact (σ.ix _).isLt
  have other (j:Nat) (sj:Small b j) (ne:j≠15):index J j=index σ j:=
    (write_other B _ s₁ sj ne).trans ((write_other A _ s₁ sj ne).trans (write_other σ _ s₁ sj ne))
  have a₁ : index A 15=d:=write_read _ _ sz
  have a₂ : index B 15=d+1:=write_read _ _ (st.down (by omega))
  have a₃ : index J 15=d+2:=write_read _ _ (st.down (by omega))
  have a₄ : index Y 15=d+2:=by
    unfold Y;split
    · exact (write_other J l sz s₁ (by omega)).trans a₃
    exact a₃
  have v₁ :=leAt (σ:=σ) (H:=H) (C:=C) (I:=I)
    (cap.down (show pc≤pc+10 by omega)) (loc.line 0 (by change 0<10;decide))
  rw [ite_eq_right (show ¬labelAt σ (.reg 11) ≤ labelAt σ (.reg 10) by
    change ¬index σ 11≤index σ 10;omega)] at v₁
  have v₂ :=movAt (σ:=σ) (H:=H) (C:=C) (I:=I)
    (cap.down (show pc+1≤pc+10 by omega)) (loc.line 1 (by change 1<10;decide)) k
  have v₃ :=addAt (σ:=A) (H:=H) (C:=C) (I:=I)
    (cap.down (show pc+2≤pc+10 by omega)) (loc.line 2 (by change 2<10;decide))
  have v₄ :=addAt (σ:=B) (H:=H) (C:=C) (I:=I)
    (cap.down (show pc+3≤pc+10 by omega)) (loc.line 3 (by change 3<10;decide))
  rw [show WordBootCursor.bump A 15=B by unfold WordBootCursor.bump;rw [show labelAt A (.reg 15)=d from a₁]] at v₃
  rw [show WordBootCursor.bump B 15=J by unfold WordBootCursor.bump;rw [show labelAt B (.reg 15)=d+1 from a₂]] at v₄
  let G:=WordBootGate.save H .inner z
  have v₅ :=captureAt (a:=.ptr 15) (σ:=J) (H:=H) (C:=C) (I:=I)
    (cap.down (show pc+4≤pc+10 by omega)) (loc.line 4 (by change 4<10;decide))
  rw [captured a₃,other (d+2) (st.down (by omega)) (by omega),tag] at v₅
  obtain ⟨t,v₆,fee⟩:=applyIf (σ:=J) (H:=G) (C:=C) (I:=I) loc h
    ((other _ s₂ (by decide)).trans k) ((other 14 (s₁.down (by decide)) (by decide)).trans v)
  have v₇ :=movAt (σ:=Y) (H:=G) (C:=C) (I:=I)
    (cap.down (show pc+7≤pc+10 by omega)) (loc.line 7 (by change 7<10;decide)) a₄
  let W:=WordBootCursor.write Y 10 (d+2)
  let R:=WordBootCursor.write W 10 (d+3)
  have v₈ :=addAt (σ:=W) (H:=G) (C:=C) (I:=I)
    (cap.down (show pc+8≤pc+10 by omega)) (loc.line 8 (by change 8<10;decide))
  have a₅ : labelAt W (.reg 10)=d+2:=write_read _ _ (st.down (by omega))
  rw [show WordBootCursor.bump W 10=R by unfold WordBootCursor.bump;rw [a₅]] at v₈
  have v₉ :=jumpAt (σ:=R) (H:=G) (C:=C) (I:=I)
    (cap.down (show pc+9≤pc+10 by omega)) (loc.line 9 (by change 9<10;decide))
  have final (j:Nat) (sj:Small b j) (ne:j≠10):index R j=index Y j:=
    (write_other W _ s₂ sj ne).trans (write_other Y _ s₂ sj ne)
  refine ⟨R,_,.more v₁ (.more v₂ (.more v₃ (.more v₄ (.more v₅
    (v₆.append (.more v₇ (.more v₈ (.one v₉)))))))),by omega,write_read _ _ st,
    (final _ s₁ (by decide)).trans a₄,?_,?_,?_,?_⟩
  · intro j sj hj ne
    rw [final j sj hj.1];unfold Y;split
    · exact (write_other J _ sz sj ne).trans (other j sj hj.2)
    exact other j sj hj.2
  · rw [final d sz (by omega)]
    unfold Y;split
    · exact write_read _ _ sl
    exact other _ sz (by omega)
  · change Y.data=σ.data;unfold Y;split <;>rfl
  change Y.out=σ.out;unfold Y;split <;>rfl

#print axioms single

structure Protected (H G:File b):Prop where
  main:G.main=H.main
  aux:G.aux=H.aux
  regs:∀r:Reg, r≠.inner→G.env r=H.env r

structure Paint (σ τ:State b f) (d l z k:Nat) (tone:Nat→Bool):Prop where
  data:τ.data=σ.data
  out:τ.out=σ.out
  endAt:index τ 10=d+3*k
  extra:index τ 15≤max (index σ 15) (d+3*k)
  cells:∀a,a<k→index τ (d+3*a)=if tone (z+a) then l else index σ (d+3*a)
  leave:∀u,Small b u→ retain u→(∀a,a<k→u≠d+3*a)→index τ u=index σ u

variable {tags : Nat→Nat} {tone : Nat→Bool}

theorem trace (loc : Lines b pc (cycle pc ret) prog)
    (pos : index σ 10=d) (last : index σ 11=d+3*k) (v : index σ 14=l)
    (base : 42≤d) (st : Small b (d+3*k))
    (tag : ∀a,a<k→index σ (d+3*a+2)=tags (z+a))
    (h : ∀a,a<k→∀G,Protected H G→
      Reads G.main (WordRAM.bind G.env .inner (tags (z+a))) matchArm (bit (tone (z+a)))):
    ∃τ B t,Run C I prog (atPC σ H pc) (.step (atPC τ B ret)) t ∧
      t≤1+k*(Tint.load matchArm+17) ∧ Protected H B ∧ Paint σ τ d l z k tone:=by
  induction k generalizing σ H d z with
  | zero=>
    have cap:Small b (pc+10):=loc.cap
    have e:=leAt (σ:=σ) (H:=H) (C:=C) (I:=I)
      (cap.down (show pc≤pc+10 by omega)) (loc.line 0 (by change 0<10;decide))
    rw [ite_eq_left (show labelAt σ (.reg 11)≤labelAt σ (.reg 10) by
      change index σ 11≤index σ 10;omega)] at e
    exact ⟨σ,H,_,.one e,by omega,⟨rfl,rfl,fun _ _=>rfl⟩,rfl,rfl,pos,
      Nat.le_max_left ..,fun a ha=>by omega,fun _ _ _ _=>rfl⟩
  | succ k ih=>
    have head:=tag 0 (by omega)
    have read:=h 0 (by omega) H ⟨rfl,rfl,fun _ _=>rfl⟩
    obtain ⟨τ,t,u,j,w⟩:=single (C:=C) (I:=I) loc pos (by omega) v base
      (st.down (by omega)) head read
    let G:=WordBootGate.save H .inner (tags z)
    have hold:Protected H G:=⟨rfl,rfl,fun r ne=>by simp [G,WordBootGate.save,bind,ne]⟩
    have last':index τ 11=d+3+3*k:=by
      rw [w.same 11 (st.down (by omega)) (by unfold retain;omega) (by omega),last];omega
    have next : index τ 14=l:=(w.same 14 (st.down (by omega)) (by unfold retain;omega) (by omega)).trans v
    have eq (a:Nat):d+3+3*a=d+3*(a+1):=by omega
    have eq' (a:Nat):z+1+a=z+(a+1):=by omega
    obtain ⟨υ,J,t',r,le,s,vv⟩:=ih (σ:=τ) (H:=G) (d:=d+3) (z:=z+1) w.cursor last' next (by omega)
      (st.down (by omega))
      (by intro a ha;rw [w.same _ (st.down (by omega)) (by unfold retain;omega) (by omega),eq,eq'];exact tag _ (by omega))
      (by intro a ha F p;rw [eq'];exact h _ (by omega) F ⟨p.main.trans hold.main,p.aux.trans hold.aux,
        fun t mf=>(p.regs t mf).trans (hold.regs t mf)⟩)
    refine ⟨υ,J,_,u.append r,?_,⟨s.main.trans hold.main,s.aux.trans hold.aux,
      fun t mf=>(s.regs t mf).trans (hold.regs t mf)⟩,vv.data.trans w.data,vv.out.trans w.out,
      vv.endAt.trans (eq k),?_,?_,?_⟩
    · rw [Nat.succ_mul];omega
    · have e:=vv.extra;rw [w.carry] at e;omega
    · intro a ha
      cases a with
      | zero=>
        change index υ d=_
        rw [vv.leave _ (st.down (by omega)) (by unfold retain;omega) (by intros;omega)]
        exact w.post
      | succ a=>
        rw [←eq,←eq',vv.cells _ (by omega),w.same _ (st.down (by omega)) (by unfold retain;omega) (by omega)]
    intro i si keep ne
    rw [vv.leave _ si keep (by intro a ha; rw [eq];exact ne _ (by omega)),
      w.same _ si keep (ne 0 (by omega))]

#print axioms trace

def pigment (σ:State b f) (H:File b) (g:Birth F P) (D N z:Nat):Bool:=
  if index σ (address D N z+2)=N+1 then false else
    Chrono.touched g (get H.main .gram 8 12 z).toNat

theorem wash (loc : Lines b pc (cycle pc ret) prog)
    (v : Double.Valid N g A) (d : Double.Forest H.main N g)
    (dir : Directory b n D N X src name) (a : g.desk=src.desk)
    (data : ∀y∈src.desk.shelf.axes,Decode.Data H.main src name y)
    (cells : ∀q,D+11*N≤q→q<D+14*N→index σ q=X.ix q)
    (pos : index σ 10=D+11*N) (last : index σ 11=D+14*N)
    (tone : index σ 14=l) (sn:Small b (N+1))
    (f : Const H.env) (len:atReg H.env .outer N):
    ∃τ B t,Run C I prog (atPC σ H pc) (.step (atPC τ B ret)) t ∧
      t≤1+N*(Tint.load matchArm+17) ∧ Protected H B ∧
      Paint σ τ (D+11*N) l 0 N (pigment σ H g D N) ∧
      (∀y∈src.desk.shelf.axes,name y<N→index τ (address D N (name y))=
        if Chrono.touched g y then l else X.ix (address D N (name y))):=by
  let tags:=fun q=>index σ (address D N q+2)
  have base:=dir.lo
  have st:=dir.cap.down (show D+11*N+3*N≤n by have:=dir.hi;omega)
  have h (z:Nat)(lt:z<N)(G:File b)(e:Protected H G):
      Reads G.main (WordRAM.bind G.env .inner (tags z)) matchArm (bit (pigment σ H g D N z)):=by
    let f':Const (WordRAM.bind G.env .inner (tags z)):=
      ⟨show atReg G.env .labels 1 by unfold atReg;rw [e.regs .labels (by decide)];exact f.one,
        show atReg G.env .scale (-1) by unfold atReg;rw [e.regs .scale (by decide)];exact f.neg,f.space⟩
    have n':atReg (WordRAM.bind G.env .inner (tags z)) .outer N:=by
      change atReg G.env .outer N;unfold atReg;rw [e.regs .outer (by decide)];exact len
    have k : atReg (WordRAM.bind G.env .inner (tags z)) .inner (tags z):=
      one_bound ((σ.ix _).isLt)
    unfold pigment
    have u: tags z=X.ix (address D N z+2):=cells _ (by unfold address;omega) (by unfold address;omega)
    by_cases m:Pane.live src name z
    · obtain ⟨y,my,rfl⟩:=m
      have idx:=u.trans (dir.hdr y my).label
      have neq:index σ (address D N (name y)+2)≠N+1:=by change tags (name y)≠N+1;omega
      rw [ite_eq_right neq,(data y my).inv,Int.toNat_natCast,e.main]
      rw [idx] at k
      exact real f' n' (by rw [idx];exact k : atReg (WordRAM.bind G.env .inner (tags (name y))) .inner (name y:Nat))
        sn v d (by rw [a];exact my) lt (data y my).inv
    have idx:=u.trans (dir.absent z lt m)
    rw [ite_eq_left (show index σ (address D N z+2)=N+1 from idx)]
    exact gap f' n' (by rw [←idx];exact k) sn
  obtain ⟨τ,B,t,run,fee,guard,cursor⟩:=trace (C:=C) (I:=I) (z:=0) (tags:=tags)
    (tone:=pigment σ H g D N) loc pos (by omega) tone base st
    (by intro j _; rw [Nat.zero_add];rfl)
    (by intro j sm;rw [Nat.zero_add];exact h j sm)
  refine ⟨τ,B,t,run,fee,guard,cursor,?_⟩
  intro y my size
  have idx : index σ (address D N (name y)+2)=name y:=
    (cells _ (by unfold address;omega) (by unfold address;omega)).trans (dir.hdr y my).label
  have w:=cursor.cells _ size
  rw [Nat.zero_add,pigment,idx,ite_eq_right (show name y≠N+1 by omega),(data y my).inv,Int.toNat_natCast,
    cells _ (by omega) (by omega)] at w
  exact w

#print axioms wash

structure Painted (X Z:Tape F) (D N:Nat) (src:Frontline F P) (name:Nat→Nat) (g:Birth F P) (l:Nat) : Prop where
  block : ∀y∈src.desk.shelf.axes,Z.ix (address D N (name y))=
    if Chrono.touched g y then l else X.ix (address D N (name y))
  free : ∀z<N,Z.ix (address D N z+1)=X.ix (address D N z+1) ∧
    Z.ix (address D N z+2)=X.ix (address D N z+2)
  fixed : ∀u,retain u→(u<D+11*N∨D+14*N≤u)→Z.ix u=X.ix u

theorem active (C : Codec F f) (I : InputROM b f)
    (loc : Lines b pc (cycle pc ret) prog)
    (v : Double.Valid N g A) (d : Double.Forest H.main N g)
    (dir : Directory b n D N X src name) (a : g.desk=src.desk)
    (data : ∀y∈src.desk.shelf.axes,Decode.Data H.main src name y)
    (small : ∀y∈src.desk.shelf.axes,name y<N)
    (pos : X.ix 10=D+11*N) (last : X.ix 11=D+14*N)
    (tone : X.ix 14=l) (sn:Small b (N+1))
    (f : Const H.env) (len:atReg H.env .outer N)
    (st : Start prog inp (pack x X pc) n)
    (buf : Buffer T S N w D X) (space : D+16*N≤X.ix (header T+1)) (hr : ret≤n):
    ∃Z B t,Run C I prog (state C H (pack x X pc)) (.step (state C B (pack x Z ret))) t ∧
      t≤1+N*(Tint.load matchArm+17) ∧ Protected H B ∧
      Painted X Z D N src name g l ∧
      Start prog inp (pack x Z ret) n ∧ Buffer T S N w D Z:=by
  let σ:=lower b C (pack x X pc)
  have eq (j:Nat) (sj:Small b j):index σ j=X.ix j:=by
    change (idx b (X.ix (idx b j).val)).val=X.ix j
    rw [idx_eq sj];exact idx_eq (dir.cap.down (st.moves.2 _))
  have hi:=dir.hi
  have lo:=dir.lo
  obtain ⟨τ,B,t,run,fee,held,p,old⟩:=wash (σ:=σ) (C:=C) (I:=I)
    loc v d dir a data (fun q _ l=>eq q (dir.cap.down (by omega)))
    ((eq 10 (f.space.down (by decide))).trans pos)
    ((eq 11 (f.space.down (by decide))).trans last)
    ((eq 14 (f.space.down (by decide))).trans tone) sn f len
  have kept (u:Nat) (su:Small b u) (mu:retain u) (out:u<D+11*N∨D+14*N≤u):
      index τ u=X.ix u:=(p.leave u su mu (by intros;omega)).trans (eq u su)
  have h : Shown C x T N D X (Ordinary.go τ ret) n:=by
    refine ⟨?_,p.data,p.out,?_⟩
    · intro i si pin
      have hw:=StencilQuiet.low T
      exact kept _ si (by unfold pinned at pin;unfold retain;omega)
        (by unfold pinned at pin;omega)
    intro i si
    change index τ i≤n
    by_cases m:i=10
    · subst i;rw [p.endAt];omega
    by_cases q:i=15
    · subst i
      have h':=p.extra
      rw [eq 15 si] at h'
      have h'' : X.ix 15≤n:=st.moves.2 _
      omega
    by_cases c:∃z,z<N ∧ i=D+11*N+3*z
    · obtain ⟨z,hz,rfl⟩:=c
      rw [p.cells _ hz,eq _ si]
      split
      · rw [←tone];exact st.moves.2 _
      exact st.moves.2 _
    rw [p.leave i si ⟨m,q⟩ (fun z hz e=>c ⟨z,hz,e⟩),eq _ si]
    exact st.moves.2 _
  obtain ⟨end₀,st',buf'⟩:=Arena.unpack h (idx_eq (dir.cap.down hr)) (Track.startAt st (Nat.le_refl _) hr) buf
  let Z:=liftTape X τ
  have r : state C B (pack x Z ret)=atPC τ B ret:=by
    unfold state;rw [show lower b C (pack x Z ret)=Ordinary.go τ ret from end₀];rfl
  have read (j:Nat) (sj:j≤n):Z.ix j=index τ j:=ite_eq_left (dir.cap.down sj)
  refine ⟨Z,B,t,by rw [r];exact run,fee,held,⟨?_,?_,?_⟩,st',buf'⟩
  · intro y hy;have u:=small y hy
    exact (read _ (by unfold address;omega)).trans (old y hy u)
  · intro z hz
    constructor <;>
      (rw [read _ (by unfold address;omega),p.leave _ (dir.cap.down (by unfold address;omega))
        (by unfold retain address;omega) (by intros;unfold address;omega)]
       exact eq _ (dir.cap.down (by unfold address;omega)))
  intro j r c;change (if j<2^b then index τ j else X.ix j)=_
  split
  next sj=>exact kept _ sj r c
  rfl

#print axioms active

end Burst

end Fuse
end Flow
end WordRAM.Native.Consult.Track

