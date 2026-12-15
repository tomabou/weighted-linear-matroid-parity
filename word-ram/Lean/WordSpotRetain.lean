import WordGiftReady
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



open Virtual.Feed (Quoted quoteBill rows Register)
open WordAudit.Foreign.Weave (emit)
set_option maxHeartbeats 900000


open WordAudit.Clock.Agenda.Selector (warm)

structure RetainedView (h y : Mem b) : Prop where
  safe : ∀p,Small b p→p≠28→p≠13→p≠8→∀i j,get y .gram p i j=get h .gram p i j
  high : ∀k,(k≤4 ∨ 6≤k ∧ k≤8)→∀i,get y .gram 13 i k=get h .gram 13 i k
  active : ∀j,j≤33→j≠3→∀k,get y .gram 8 j k=get h .gram 8 j k
  other : ∀a,a≠.gram→y a=h a

theorem RetainedView.lift (v : RetainedView h₀ h₁) (f : Photo.Safe h₁ Y) (sm : Small b 66) :
    RetainedView h₀ Y:=by
  have g (p : Nat) (sp : Small b p) (ne : p≠28) (i j : Nat) :
      get Y .gram p i j=get h₁ .gram p i j:=by
    have t : Small b (idx b i).val:=(idx b i).isLt
    have eq : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq t)
    simpa only [get,eq] using f.gr p sp _ t ne j
  exact ⟨fun p sp ne np nr i j=>(g p sp ne i j).trans (v.safe p sp ne np nr i j),
    fun k l i=>(g _ (sm.down (by decide : 13≤66)) (by decide) i k).trans (v.high k l i),
    fun k l ne i=>(g _ (sm.down (by decide : 8≤66)) (by decide) k i).trans (v.active k l ne i),
    fun a ne=>(f.other _ ne).trans (v.other _ ne)⟩

theorem exposeAll (cfg : ReadyFile H m) (len : atReg H.env .terms N)
    (r : tracks H.main 0 N (number A₀)) :
    ∃Y,Exec H.main H.env exposure Y (45+N*51) ∧ RetainedView H.main Y ∧
      get Y .gram 13 0 5=m ∧ Present Y N A₀.shelf.axes:=by
  let G:=WordRAM.put H.main .gram 13 0 5 m
  have a:=cfg.constants
  have t : Exec H.main H.env savedHead G 41:=.store (a.literal _ (by decide)) .zero
    (a.literal _ (by decide)) (var_read cfg.hit)
  have af : Chrono.Frame H.main G 13 0:=Chrono.Frame.id.put _ _
  have rows : tracks G 0 N (number A₀):=fun i hi=>
    (af.gr 8 (a.space.down (by decide)) 0 small_zero (by decide) _).trans (r i hi)
  obtain ⟨y,e,w,v⟩:=visible a len rows
  have sm:=a.space
  rw [show 45+N*51=41+(4+N*51) by omega]
  refine ⟨y,.both t e,⟨?_,?_,?_,fun _ n=>(w.other _ n).trans (af.other _ n)⟩,?_,v⟩
  · intro p sp _ np nr i j
    have t : Small b (idx b i).val:=(idx b i).isLt
    have eq : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq t)
    simpa only [get,eq] using (w.gr p sp _ t (.inl nr) j).trans (af.gr _ sp _ t (.inl np) j)
  · intro k l i
    have t : Small b (idx b i).val:=(idx b i).isLt
    have eq : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq t)
    have sk : Small b k:=sm.down (by omega)
    have ne : (idx b k).val ≠ 5:=by rw [idx_eq sk];omega
    have pre : get G .gram 13 i k=get H.main .gram 13 i k:=by
      simp only [G,get,WordRAM.put,ne,and_false,ite_false]
    rw [←pre]
    simpa only [get,eq] using w.gr 13 (sm.down (by decide)) _ t (by omega) k
  · intro j l ne k
    have sj:=sm.down (show j≤66 by omega)
    exact (w.gr 8 (sm.down (by decide)) _ sj (.inr ne) k).trans
      (af.gr 8 (sm.down (by decide)) _ sj (.inl (by decide)) k)
  rw [w.gr 13 (sm.down (by decide)) _ small_zero (by decide)]
  unfold G
  rw [read_put _ _ _ (sm.down (by decide)) small_zero (sm.down (by decide)) _ _ _ cfg.hit.fit]
  rfl

theorem RetainedView.weak (v:RetainedView h₀ h₁) : View h₀ h₁:=
  ⟨v.safe,fun k m=>v.high k (.inl m),v.active,v.other⟩

theorem stepFileAll (site : Lines b q programAt prog) (cfg : ReadyFile H m)
    (len : index σ 1=N) (roles : Flags H.main N s.line.desk) (mark : Marker.Stored H.main s.line)
    (coverage : ∀i∈axes s,i<N) :
    ∃G t,Run C I prog (atPC σ H q) (.step (atPC σ G (q+3))) t ∧
      t≤70+1251*N ∧ RetainedView H.main G.main ∧ get G.main .gram 13 0 5=m ∧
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
  obtain ⟨y,ex,view,head,pres⟩:=exposeAll reg n roles.rows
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

theorem prepareAll (site : Lines b q (prepare T q) prog)
    (en : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (disp : Display C x X σ n) (bf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (cfg : ReadyFile H m) (roles : Flags H.main (physical inp.n) s.line.desk)
    (mark : Marker.Stored H.main s.line) (live : Standing H sc inp s V M m Q.origin)
    (head : Small b (header T+5)) :
    ∃τ G t,Run C I prog (atPC σ H q) (.step (atPC τ G (q+37))) t ∧
      t≤77+1481*physical inp.n ∧ Display C x X τ n ∧
      (∀k,(k≤4 ∨ 6≤k ∧ k≤8)→∀i,get G.main .gram 13 i k=get H.main .gram 13 i k) ∧
      PrimedWeak T inp sc s name S X G n top Q V M D₀ m K:=by
  have sm:=cfg.constants.space
  have cover:=(WordOrbit.Packed.high en.en.legal en.en.reached).2
  have idx : index σ 1=physical inp.n:=
    (disp.fixed _ (sm.down (by decide)) (.inl (by decide))).trans bf.live.factors.dim
  obtain ⟨first,tail⟩:=Sweep.split site
  obtain ⟨second,last⟩:=Sweep.split tail
  obtain ⟨L,u,run,fee,w,h,vis,snap,aux,same⟩:=stepFileAll (C:=C) (I:=I) first cfg idx roles mark cover
  have sv:=w.weak.surface sm
  have flags:=sv.flags roles
  have ctx:=live.move (B:=L) w.weak
  have hist:History L sc inp s V M m Q.origin:=⟨ctx.prior,ctx.focus,ctx.ledger,snap,h⟩
  obtain ⟨η,path,dt,start⟩:=Sweep.ready (I:=I) (H:=L) (p:=q+3) second
    (sm.down (by decide)) en.dir.hi en.dir.cap head bf disp
  have c : Const L.env:=⟨by unfold atReg;rw [same _ (by decide)];exact cfg.constants.one,
    by unfold atReg;rw [same _ (by decide)];exact cfg.constants.neg,sm⟩
  have loc:Decode.Placed b (q+25) prog:=⟨last.cap,last.line⟩
  obtain ⟨τ,G,cost,jump,rate,progress,finish⟩:=Decode.scan (I:=I) loc en.dir dt
    en.model.toIndexed start vis c
  have surf:=sv.trans (scanned progress.same sm)
  have keep (r : Reg) (a₁:r≠.outer) (a₂:r≠.inner) (a₃:r≠.seen) (a₄:r≠.terms):
      G.env r=H.env r:=(progress.fresh _ a₁ a₂ a₃).trans (same _ a₄)
  have tab : TripleTable G V M m (highRows inp) (highWidth inp) K:=by
    have tb:=en.bank.store
    refine ⟨?_,?_,by rw [progress.aux,aux];exact tb.aux,?_,tb.norm,tb.size⟩
    · unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact tb.br
    · unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact tb.bw
    intro i mi
    unfold get;rw [progress.same.other _ (by decide),w.other _ (by decide)];exact tb.main _ mi
  have posts:=surf.flags roles
  refine ⟨τ,G,_,run.append (path.append jump),by omega,finish,
    fun k l i=>(away progress.same 13 (sm.down (by decide)) (by decide) i k).trans (w.high k l i),
    surf.postWeak posts en tab,
    ⟨?_,?_,?_,progress.const⟩,posts,progress.active,
    fun i mi=>(surf.keep 18 (by decide) (by decide) (by decide) _).trans (mark _ mi),
    hist.move sm (away progress.same),fun i mi=>progress.partials i (cover i mi) mi⟩
  · unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact cfg.hit
  · unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact cfg.blk
  unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact cfg.dig

theorem postAll (site : Lines b q (prepare T q) prog)
    (headerSite : Lines b (q+37) (prompt T (q+37)) prog)
    (prefixAt : front.length=q+37+depth T)
    (entry : prog=front++Virtual.Feed.script front.length++tail)
    (ok:Small b (front.length+17))
    (weak : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (disp : Display C x X σ n) (bf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (cfg : ReadyFile H m) (roles : Flags H.main (physical inp.n) s.line.desk)
    (mark : Marker.Stored H.main s.line) (live : Standing H sc inp s V M m Q.origin)
    (head : Small b (header T+5)) (a : Start prog inp (pack x X pc) n)
    (max:Small b (8*K)) (room:Room b 8 1 16 (highWidth inp))
    (size:Small b (rows (baseAt T inp.n) (physical inp.n))) (lo:m≤baseAt T inp.n)
    (fit:Small b (n+warm (physical inp.n))):
    let N:=physical inp.n
    let D:=directory T inp.n
    let z:=n+warm N
    ∃τ G u L R A,Run C I prog (atPC σ H q) (.step (atPC τ G (front.length+18))) u ∧
      u≤prebill T inp.n m ∧ Display C x X τ z ∧
      index τ 17=D+11*N ∧ index τ 19=N ∧ index τ 20=baseAt T inp.n ∧
      Posted T inp sc s name S X G z top Q V M D₀ m K L R A ∧
      (∀k,(k≤4 ∨ 6≤k ∧ k≤8)→∀i,get G.main .gram 13 i k=get H.main .gram 13 i k):=by
  have sm:=cfg.constants.space
  obtain ⟨η,B,u₀,path,b₀,d₀,h₀,pr⟩:=
    prepareAll (I:=I) site weak disp bf cfg roles mark live head
  have d₁ : Display C x X (Ordinary.go η (q+37)) n:=⟨d₀.fixed,d₀.data,d₀.out,d₀.low⟩
  have init : (Ordinary.go η (q+37)).pc.val=q+37:=idx_eq (headerSite.cap.down (Nat.le_add_right _ _))
  obtain ⟨τ,u₁,headerRun,b₁,here,p₁,p₂,p₃,_,d₂⟩:=
    WordAudit.Clock.Agenda.Selector.warmRun (I:=I) (H:=B) d₁ bf a head headerSite init fit
  have e:τ.pc.val=front.length:=here.trans prefixAt.symm
  have eq : atPC τ B front.length=⟨τ,B⟩:=by
    rw [←e];simp only [atPC,Ordinary.go,show idx b τ.pc.val=τ.pc from Fin.ext (idx_eq τ.pc.isLt)]
  obtain ⟨G,u₂,L,R,A,quotes,b₂,v,keep,_⟩:=
    postAt (C:=C) (I:=I) pr p₂ p₃ max room size lo (Nat.le_add_right _ _) fit front tail ok
  rw [←entry,eq] at quotes
  exact ⟨τ,G,_,L,R,A,path.append (headerRun.append quotes),by unfold prebill;omega,
    d₂,p₁,p₂,p₃,v,fun k l i=>(keep 13 (sm.down (by decide)) (by decide) i k).trans (h₀ k l i)⟩

#print axioms postAll

end Grow
end Flow
end WordRAM.Native.Consult.Track
