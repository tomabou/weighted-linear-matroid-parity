import WordSpotInvoke
import WordSpotCross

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


structure Across (h y:Mem b):Prop where
  high:∀k,(k≤4 ∨ 6≤k ∧ k≤8)→∀i,get y .gram 13 i k=get h .gram 13 i k
  other:∀p,Small b p→p≠28→p≠13→p≠8→p≠26→∀i j,get y .gram p i j=get h .gram p i j
  low:∀j,j≤33→j≠3→(j<12∨14<j)→∀i,get y .gram 8 j i=get h .gram 8 j i

theorem prepareKeep (site : Lines b q (prepare T q) prog)
    (en : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (disp : Display C x X σ n) (bf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (cfg : ReadyFile H m) (roles : Flags H.main (physical inp.n) s.line.desk)
    (mark : Marker.Stored H.main s.line) (live : Standing H sc inp s V M m Q.origin)
    (head : Small b (header T+5)) :
    ∃τ G t,Run C I prog (atPC σ H q) (.step (atPC τ G (q+37))) t ∧
      t≤77+1481*physical inp.n ∧ Display C x X τ n ∧
      Across H.main G.main ∧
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
    ⟨fun k l i=>(away progress.same 13 (sm.down (by decide)) (by decide) i k).trans (w.high k l i),
     fun p sp n₀ n₁ n₂ _ i j=>(away progress.same p sp n₂ i j).trans (w.safe p sp n₀ n₁ n₂ i j),
     fun j l ne ok i=>(progress.same.gr 8 (sm.down (by decide)) j (sm.down (by omega)) (.inr ok) i).trans
       (w.active j l ne i)⟩,
    surf.postWeak posts en tab,
    ⟨?_,?_,?_,progress.const⟩,posts,progress.active,
    fun i mi=>(surf.keep 18 (by decide) (by decide) (by decide) _).trans (mark _ mi),
    hist.move sm (away progress.same),fun i mi=>progress.partials i (cover i mi) mi⟩
  · unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact cfg.hit
  · unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact cfg.blk
  unfold atReg;rw [keep _ (by decide) (by decide) (by decide) (by decide)];exact cfg.dig

theorem postKeep (site : Lines b q (prepare T q) prog)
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
      Across H.main G.main:=by
  have sm:=cfg.constants.space
  obtain ⟨η,B,u₀,path,b₀,d₀,h₀,pr⟩:=
    prepareKeep (I:=I) site weak disp bf cfg roles mark live head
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
    d₂,p₁,p₂,p₃,v,
    ⟨fun k l i=>(keep 13 (sm.down (by decide)) (by decide) i k).trans (h₀.high k l i),
      fun p sp a b c d i j=>(keep p sp d i j).trans (h₀.other p sp a b c d i j),
      fun j l ne ok i=>(keep 8 (sm.down (by decide)) (by decide) j i).trans (h₀.low j l ne ok i)⟩⟩

#print axioms postKeep

end Grow
end Flow
end WordRAM.Native.Consult.Track

namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing postKeep Across prepare prompt baseAt prebill)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)

/-- Prepares the live history, quotes both price families, and executes both
ordered probes on the same physical file, including both false-hit resumes. -/
theorem probe (en:Weak recipe.tab u sc x name S X H n top Q V M D₀ m K)
    (cfg:ReadyFile H m) (roles:Flags H.main (physical u.n) x.line.desk)
    (mark:Marker.Stored H.main x.line) (live:Standing H sc u x V M m Q.origin)
    (hcap:Small b (header recipe.tab+5))
    (max:Small b (8*K)) (lim:Room b 8 1 16 (highWidth u))
    (size:Small b (rows (baseAt recipe.tab u.n) (physical u.n))) (lo:m≤baseAt recipe.tab u.n)
    (root:Rooted recipe.tab sc u x V M m H) (weights:Ix b→Word b)
    (d₀:Display C control X σ n)
    (bf:Buffer recipe.tab S (physical u.n) (FiveBound.width u.n) (directory recipe.tab u.n) X)
    (start:Start prog u (pack control X pc) n)
    (hi:directory recipe.tab u.n+120*physical u.n≤X.ix (header recipe.tab+1))
    (atlas:Shelf.Atlas σ (directory recipe.tab u.n) (physical u.n) (grand u))
    (pos:σ.pc.val=pc)
    (site:At pc (mounted recipe pc meet rise) prog)
    (step:probePc recipe.tab pc≤n)
    (fit:closedPc recipe (probePc recipe.tab pc)≤n) (yes:meet≤n) (no:rise≤n)
    (room:Small b (n+mountedMax recipe u x)):
    let D:=directory recipe.tab u.n
    let N:=physical u.n
    let dest:=readyPc x meet rise (closedPc recipe (probePc recipe.tab pc))
    ∃J Z j z L U,Run C (env C u weights) prog ⟨σ,H⟩
        (.step (FieldCPU.state C J (pack control Z dest))) j ∧ j≤mountedCost recipe u x m ∧
      n≤z ∧ z≤n+mountedMax recipe u x ∧
      Buffer recipe.tab S N (FiveBound.width u.n) D Z ∧
      (∀i,surviving D N i→Z.ix i=X.ix i) ∧ D+120*N≤Z.ix (header recipe.tab+1) ∧
      Start prog u (pack control Z dest) z ∧ Across H.main J.main ∧
      Roots J x name Z z (selected x) ∧
      Shelf.Atlas (lower b C (pack control Z dest)) D N (grand u) ∧
      Display C control Z (lower b C (pack control Z dest)) z ∧
      Remaining recipe.tab u sc x name S Z J z top Q V M D₀ m K L U:=by

  obtain ⟨L₁,L₂,⟨front,tail,len,eq⟩,L₃⟩:=mount site (room.down (step.trans (Nat.le_add_right ..)))
  have pre:Small b (front.length+17):=room.down (by
    rw [len]
    unfold probePc at step
    omega)
  unfold mountedMax at room
  obtain ⟨τ,G,j,L,R,A,r,v,d₁,k₁,k₂,k₃,issued,gr⟩:=postKeep (I:=env C u weights)
    L₁ L₂ len eq pre en d₀ bf cfg roles mark live hcap start max lim size lo (room.down (by omega))
  have e:atPC σ H pc=⟨σ,H⟩:=by
    have t:idx b pc=σ.pc:=Fin.ext (pos ▸ idx_eq σ.pc.isLt)
    simp only [atPC,Ordinary.go,t]
  rw [e,len] at r
  let dest:=probePc recipe.tab pc
  let moved:=Ordinary.go τ dest
  have move:Display C control X moved (n+warm (physical u.n)):=⟨d₁.fixed,d₁.data,d₁.out,d₁.low⟩
  have here:moved.pc.val=dest:=idx_eq (room.down (step.trans (Nat.le_add_right _ _)))
  have ready:Rooted recipe.tab sc u x V M m G:=root.carry (fun k hk=>gr.high k (.inl (by omega)))
  have le:n≤n+warm (physical u.n):=Nat.le_add_right .. 
  have go:Start prog u (pack control X dest) (n+warm (physical u.n)):=
    ⟨⟨step.trans le,fun i=>(start.moves.2 i).trans le⟩,start.prog.trans le,start.rows.trans le,
      start.pairs.trans le,start.columns.trans le⟩
  obtain ⟨J,Z,u₁,z,run,cost,nz,bnd,buf,old,h₁,run₁,same,pin,book,valid,active⟩:=
    drive issued ready weights move bf go hi (carryAtlas atlas d₀ move) k₁ k₂ k₃ here L₃
      (fit.trans le) (yes.trans le) (no.trans le) (by rwa [Nat.add_assoc])
  refine ⟨J,Z,_,z,L,R,r.append run,Nat.add_le_add v cost,le.trans nz,by
    unfold mountedMax;omega,buf,old,h₁,run₁,?_,pin,book,valid,active⟩
  exact ⟨fun k hk i=>by unfold WordRAM.get; rw [same]; exact gr.high k hk i,
    fun j sj a b c d i k=>by unfold WordRAM.get;rw [same];exact gr.other j sj a b c d i k,
    fun j l ne ok i=>by unfold WordRAM.get;rw [same];exact gr.low j l ne ok i⟩

#print axioms probe
end WordAudit.Clock.Agenda.Send



namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed.CopyMap
variable {q W maxRows:Nat}

open FieldCPU.ContactSeed
open Consult.Track (preFee)
open Consult.Track.Flow.Grow (baseAt)

theorem mountedLen (a:Recipe .rect (2*k) (4*k+1)) (pc meet rise:Nat):
    pc+(mounted a pc meet rise).length=closedPc a (probePc a.tab pc):=by
  have first:(Consult.Track.Flow.Grow.prepare a.tab pc).length=37:=rfl
  have second:(Consult.Track.Flow.Grow.prompt a.tab (pc+37)).length=Consult.Track.Flow.Grow.depth a.tab:=
    WordAudit.Foreign.Weave.span ..
  have third:(Virtual.Feed.script (quotePc a.tab pc)).length=18:=rfl
  rw [mounted,List.length_append,List.length_append,List.length_append,first,second,third,
    ←driverLen _ _ meet rise]
  unfold probePc quotePc
  omega

/-- The entire contact-boundary block from the snapshot, alias setup, true
sender sort and field search through history copying, without a second search. -/
theorem lastVisit (en:Weak recipe.tab u sc x name S X H n top Q V M D₀ m K)
    (cfg:ReadyFile H m) (roles:Flags H.main (physical u.n) x.line.desk)
    (mark:Marker.Stored H.main x.line) (live:Standing H sc u x V M m Q.origin)
    (hcap:Small b (header recipe.tab+5))
    (max:Small b (8*K)) (lim:Room b 8 1 16 (highWidth u))
    (size:Small b (rows (baseAt recipe.tab u.n) (physical u.n))) (lo:m≤baseAt recipe.tab u.n)
    (root:Rooted recipe.tab sc u x V M m H) (weights:Ix b→Word b)
    (d₀:Display C control X σ n)
    (bf:Buffer recipe.tab S (physical u.n) (FiveBound.width u.n) (directory recipe.tab u.n) X)
    (start:Start prog u (pack control X pc) n)
    (hi:directory recipe.tab u.n+120*physical u.n≤X.ix (header recipe.tab+1))
    (atlas:Shelf.Atlas σ (directory recipe.tab u.n) (physical u.n) (grand u))
    (pos:σ.pc.val=pc)
    (site:At pc (mounted recipe pc meet rise) prog)
    (fit:closedPc recipe (probePc recipe.tab pc)≤n) (yes:meet+46≤n) (no:rise≤n)
    (room:Small b (n+mountedMax recipe u x))
    (hit:Contact x) (loc:At meet (crossCode recipe.tab meet q) prog)
    (wt:WordSize.Axis.Integers sc u W) (bound:WordSize.maxPrice u W≤K)
    (pair:Linear.RoomFor b 2 1 K (highWidth u) 1 1) (sm:Small b maxRows)
    (free:m+closeCount x (physical u.n)≤maxRows)
    (stamp:Small b (slot (directory recipe.tab u.n) (physical u.n)+1))
    (history:CopyMap.History H.main x.book (physical u.n))
    (routes:Chrono.Record.Data H.main (physical u.n) x):
    let N:=physical u.n
    let l:=m+closeCount x N
    let dest:=meet+46
    ∃B t V' M' Q' D' Z z,
      Run C (env C u weights) prog ⟨σ,H⟩ (.step (FieldCPU.state C B (pack control Z dest))) t ∧
      t≤mountedCost recipe u x m+(terminalFee u x maxRows+preFee u.n) ∧
      n≤z ∧ z≤n+mountedMax recipe u x ∧
      Open recipe.tab C u sc x name S control Z (lower b C (pack control Z dest)) B z Q' V' M' D' l K ∧
      tracks B.main 0 N (Tint.number x.line.desk) ∧
      Start prog u (pack control Z dest) z ∧
      Display C control Z (lower b C (pack control Z dest)) z ∧
      (∀i<N,get B.main .gram 7 (N+1) i=(x.book.copied x.line.desk.vacant i:Int)+1) ∧
      CopyMap.History B.main x.book N ∧ Chrono.Record.Data B.main N x ∧
      Z.ix (header recipe.tab+1)=X.ix (header recipe.tab+1):=by
  have step:probePc recipe.tab pc≤n:=by
    rw [←driverLen _ _ meet rise] at fit
    omega
  obtain ⟨J,Z,j,z,L,U,run,cost,ge,le,buf,high,_,st,across,pin,_,display,r⟩:=
    probe en cfg roles mark live hcap max lim size lo root weights d₀ bf start hi atlas pos site step fit
      (by omega) no room
  have dest:readyPc x meet rise (closedPc recipe (probePc recipe.tab pc))=meet:=by
    obtain ⟨i,j,e⟩:=hit.2
    simp only [readyPc,e,Option.isSome_some,ite_true]
  rw [dest] at run st display
  have space:=cfg.constants.space
  have a:=across.other 2 (space.down (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h:CopyMap.History J.main x.book (physical u.n):=
    ⟨fun j hj=>(a _ _).trans (history.left j hj),fun j hj=>(a _ _).trans (history.right j hj),history.bound⟩
  have e:=across.other 15 (space.down (by decide)) (by decide) (by decide) (by decide) (by decide)
  have rt:Chrono.Record.Data J.main (physical u.n) x:=fun k hk i hi=>(e _ _).trans (routes k hk i hi)
  have beg:(lower b C (pack control Z meet)).pc.val=meet:=idx_eq (en.dir.cap.down (show meet≤n by omega))
  obtain ⟨B,t,V',M',Q',D',ev,c,_,op,rows,post,out,copy,his,routes'⟩:=
    copied (I:=env C u weights) r display buf pin hit loc beg space (yes.trans ge) wt bound pair sm free st stamp h rt
  have ht:49≤header recipe.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  exact ⟨B,_,V',M',Q',D',Z,z,run.append ev,Nat.add_le_add cost c,ge,le,op,rows,post,out,copy,his,
    routes',high _ (by unfold surviving directory;omega)⟩


theorem maxCost (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (x:Sheet F P) (m:Nat):mountedMax a u x≤mountedCost a u x m:=by
  have one (lane:Bool) (d r w:Nat):
      allowance a u x lane d≤Spot.fee a u x lane d r w:=by
    unfold allowance Spot.fee Consult.Track.Live.rate
    have :=Nat.mul_le_mul_left (x.line.desk.domain (kind lane)).length
      (Nat.le_add_left (Consult.bump a u) (d*Spot.charge r w +55))
    omega
  have x₀:=one true (height (grand u)) (highRows u) (highWidth u)
  have x₁:=one false (height (grand u)) (highRows u) (highWidth u)
  have h:=tripCost a u x
  unfold mountedMax tripMax mountedCost slack Consult.Track.Flow.Grow.prebill
  unfold playFee at h
  omega

#print axioms maxCost
#print axioms lastVisit
end WordAudit.Clock.Agenda.Send
