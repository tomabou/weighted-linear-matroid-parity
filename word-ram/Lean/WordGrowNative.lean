import WordGrowIntake
import WordGrowChain
import WordGiftAtlas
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

namespace Stage

variable {R₀' L₀':Nat}

structure FuseROM (a:Recipe .rect (2*k) (4*k+1)) (b n pc N:Nat) (prog:List Code) where
  front : List Code
  tail : List Code
  layout : prog=front++journal++tail
  arm : Lines b pc Neck.setup prog
  names : Lines b (pc+8) Neck.obtainNames prog
  control : Board a b n (pc+13) front.length N prog
  endAt : front.length+19≤n

theorem SealAfter.old (c:Armed H G N s name top i j r) (f:Crossed G J)
    (z:SealAfter J B N s i j top R₀' L₀') : SealAfter H B N s i j top R₀' L₀' :=by
  refine ⟨z.placed,z.index,z.present,z.live,z.hist,z.aux.trans (f.aux.trans c.aux),z.slot,z.blocks,z.width,
    z.counter,?_,?_⟩
  · intro a ha;rw [z.other a ha,f.main];exact c.arm.other _ ha
  intro p sp p₂ p₅ p₇ p₈ p₁₄ j k h
  rw [z.kept p sp p₂ p₅ p₇ p₈ p₁₄ j k h,f.main]
  have sj:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
  have q:=c.arm.same p sp _ sj (.inl p₈) k
  unfold get at q ⊢
  rw [show WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j from Fin.ext (idx_eq sj)] at q
  exact q

def price (a:Recipe .rect (2*k) (4*k+1)) (n lost t:Nat) :=
  448+1034*physical n + editPrice a n lost t + (774*physical n+470)

theorem execute (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled a.tab sc inp s) (ch : Charge s i j r name top (physical inp.n) D₁ E₅)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (tr : Tracked inp s D₁) (step : Debit en.reached.authorized.1 D₁ (target s i j) E₅ .edit)
    (c:Const H.env) (left:atReg H.env .blk i) (right:atReg H.env .hit j)
    (bl : atReg H.env .blocks R₀') (wi : atReg H.env .width L₀')
    (src:Cargo H.main (physical inp.n) s name top)
    (flags : Flags H.main (physical inp.n) s.line.desk)
    (model : Model s.line name top S)
    (dir : Directory b n D (physical inp.n) X s.line name)
    (st : Start prog inp (pack x X p) n) (disp : Display C x X σ n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (head : header a.tab+5≤D) (sp : D+16*physical inp.n≤X.ix (header a.tab+1))
    (rom : FuseROM a b n pc (physical inp.n) prog)
    (room : ∀z,z*width inp.n≤FiveStore.width S+1+reward E₅ →
      Small b (n+price a inp.n (marks (physical inp.n) s.line i j).length z)) :
    ∃Z B U t cost,
      let z:=n+price a inp.n (marks (physical inp.n) s.line i j).length t
      Run C (env C inp weights) prog (atPC σ H pc) (.step (state C B (pack x Z (rom.front.length+19)))) cost ∧
      cost≤price a inp.n (marks (physical inp.n) s.line i j).length t ∧
      t*width inp.n+FiveStore.width U+reward D₁≤FiveStore.width S+1+reward E₅ ∧
      SealAfter H B (physical inp.n) s i j top R₀' L₀' ∧ Start prog inp (pack x Z (rom.front.length+19)) z ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧
      Model (s.line.joining i j) (next s i j name top) (top+2) U ∧
      Directory b z D (physical inp.n) Z (s.line.joining i j) (next s i j name top) ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀u,D+16*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u:=by
  have sn:=dir.cap
  have hd:=dir.hi
  have dim:index σ 1=physical inp.n:=
    (disp.fixed _ (c.space.down (by decide)) (.inl (by decide))).trans buf.live.factors.dim
  have size:Small b (physical inp.n+1):=sn.down (by have:=ch.space;omega)
  obtain ⟨G,g,r₀,k₀,armed⟩:=intake (C:=C) (I:=env C inp weights) en meet same ch.stem c left right src flags dim
    size rom.arm rom.names
  obtain ⟨sock⟩:=seatsAt rom.control sn ch
  have view:Display C x X (Ordinary.go σ (pc+13)) n:=⟨disp.fixed,disp.data,disp.out,disp.low⟩
  have pos:Small b (pc+13):=rom.names.cap
  have cargo:=armed.cargo
  obtain ⟨Z,J,U,t,u,r₁,k₁,pay,h,start,bf,mdl,d₁,n₁,grow,free⟩:=
    chain C weights en ch meet same arcF (valid en i j r) armed.arm.forest cargo.data armed.nm
      cargo.nums cargo.placed.count cargo.marker model dir st view buf head sp rom.control.rail (idx_eq pos)
      sock (fun l f=>(room l f).down (by unfold price;omega))
  have after:=room t (by omega)
  have cap:Small b (n+editPrice a inp.n (marks (physical inp.n) s.line i j).length t):=
    after.down (by unfold price;omega)
  have eq: index (lower b C (pack x Z rom.front.length)) 19=physical inp.n:=
    ((clean C start cap (c.space.down (by decide))).2 _ (c.space.down (by decide))).trans n₁
  have r:tracks J.main 0 (physical inp.n) (number s.line.desk):=by
    rw [h.main]
    exact fun k m=>armed.arm.links.rows k (by omega)
  have bh : atReg J.env .blocks R₀':=by
    unfold atReg;rw [h.same _ (by decide) (by decide) (by decide),armed.blocks];exact bl
  have wh : atReg J.env .width L₀':=by
    unfold atReg;rw [h.same _ (by decide) (by decide) (by decide),armed.width];exact wi
  have nm:=armed.nm
  obtain ⟨B,f,r₂,k₂,z⟩:=post C (env C inp weights) en ch meet same arcF tr step
    (h.const nm.const) (h.reg nm.left (by decide) (by decide) (by decide))
    (h.reg nm.right (by decide) (by decide) (by decide))
    (h.reg nm.prev (by decide) (by decide) (by decide)) (h.reg nm.fresh (by decide) (by decide) (by decide))
    bh wh (by rw [h.main];exact cargo) r (by rw [h.main];exact armed.arm.live) size eq rom.front rom.tail
    (sn.down (by have:=rom.endAt;omega))
  rw [←rom.layout] at r₂
  exact ⟨Z,B,U,t,_,(r₀.append r₁).append r₂,Nat.add_le_add (Nat.add_le_add k₀ k₁) k₂,pay,
    z.old armed h,Track.startAt start (by unfold price;omega) (rom.endAt.trans (Nat.le_add_right _ _)),bf,mdl,
    up d₁ (fun _ _=>rfl) (by unfold price;omega) after,grow,free⟩
#print axioms execute
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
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

namespace Stage

namespace Layout
set_option maxHeartbeats 850000

/-- A region placed in an actual list of machine words. -/
def Region (prog:List Code) (p:Nat) (words:List Code) : Prop :=
  ∃f t,prog=f++words++t ∧ p=f.length

variable {u₀ u₁:List Code} {cmd:StencilCode.Cmd}
theorem Region.part (h:Region prog p (u₀++u₁)) (eq:p+u₀.length=q):
    Region prog p u₀ ∧ Region prog q u₁:=by
  obtain ⟨f,t,rfl,rfl⟩:=h
  exact ⟨⟨f,u₁++t,by simp [List.append_assoc],rfl⟩,⟨f++u₀,t,
    by simp [List.append_assoc],by rw [List.length_append,eq]⟩⟩

theorem Region.line (h:Region prog p u₀) (cap:Small b prog.length) : Lines b p u₀ prog:=by
  obtain ⟨f,t,rfl,rfl⟩:=h
  exact ⟨cap.down (by rw [List.length_append,List.length_append];omega),
    WordBootCell.embedded f _ t⟩

theorem Region.site (h:Region prog p (FieldCPU.place cmd p q)) : Site prog cmd p q:=by
  obtain ⟨f,t,rfl,rfl⟩:=h
  exact ⟨f,t,rfl,rfl⟩

theorem Region.low (h:Region prog p u₀) (cap:prog.length≤n) : p≤n:=by
  obtain ⟨f,t,rfl,rfl⟩:=h
  rw [List.length_append,List.length_append] at cap;omega

theorem Region.high (h:Region prog p u₀) (cap:prog.length≤n) : p+u₀.length≤n:=by
  obtain ⟨f,t,rfl,rfl⟩:=h
  rw [List.length_append,List.length_append] at cap;omega

theorem placedLength (cmd:StencilCode.Cmd) (p q:Nat):
    (FieldCPU.place cmd p q).length=StencilCode.size cmd+1:=by
  simp [FieldCPU.place,StencilCode.length]

def bankAt (T:TensorBlocks.Table) (p:Nat):=p+13+lane T+2
def saveAt (T:TensorBlocks.Table) (p:Nat):=bankAt T p+71
def paintAt (T:TensorBlocks.Table) (p:Nat):=saveAt T p+3
def mintAt (T:TensorBlocks.Table) (p:Nat):=paintAt T p+10
def driveAt (T:TensorBlocks.Table) (p:Nat):=mintAt T p+(StencilCode.size Press.attachBoth+1)
def yesAt (T:TensorBlocks.Table) (p:Nat):=driveAt T p+(lane T+(43+2))
def noAt (T:TensorBlocks.Table) (p:Nat):=yesAt T p+2
def returnAt (T:TensorBlocks.Table) (p:Nat):=noAt T p+2
def giveAt (a:Recipe .rect (2*k) (4*k+1)) (p:Nat):=returnAt a.tab p+len a
def stampAt (a:Recipe .rect (2*k) (4*k+1)) (p:Nat):=giveAt a p+2
def finishAt (a:Recipe .rect (2*k) (4*k+1)) (p:Nat):=stampAt a p+19

def line (a:Recipe .rect (2*k) (4*k+1)) (p:Nat) (mask:Bool→Nat) :List Code:=
  let T:=a.tab
  Neck.setup ++ (Neck.obtainNames ++ (prep T (p+13) ++
    (Bank.series byPointer (bankAt T p) ++
    (FieldCPU.place (StencilCode.block savePair) (saveAt T p) (paintAt T p) ++
    (Burst.cycle (paintAt T p) (mintAt T p) ++
    (FieldCPU.place Press.attachBoth (mintAt T p) (driveAt T p) ++
    (Bind.body T (driveAt T p) ingress high (yesAt T p) (noAt T p) ++
    (FieldCPU.place (StencilCode.block pump) (yesAt T p) (mask true) ++
    (FieldCPU.place (StencilCode.block pump) (noAt T p) (mask false) ++
    (lung a (returnAt T p) (giveAt a p) ++
    (FieldCPU.place (StencilCode.block reload) (giveAt a p) (stampAt a p) ++ journal)))))))))))

theorem prepSize (T:TensorBlocks.Table) (p:Nat):(prep T p).length=lane T+2:=by
  rw [prep,List.length_append,WordAudit.Foreign.Weave.span];rfl

theorem bodySize (T:TensorBlocks.Table) (p l r:Nat):
    (Bind.body T p ingress high l r).length=lane T+(43+2):=by
  rw [Bind.body,List.length_append,List.length_append,WordAudit.Foreign.Weave.span,Bind.span];rfl

theorem lineSize (a:Recipe .rect (2*k) (4*k+1)) (p:Nat) (mask:Bool→Nat):
    p+(line a p mask).length=finishAt a p:=by
  simp only [line,List.length_append,show Neck.setup.length=8 from rfl,show Neck.obtainNames.length=5 from rfl,
    prepSize,Bind.span,show byPointer.length=10 from rfl,placedLength,
    show StencilCode.size (StencilCode.block savePair)=2 from rfl,bodySize,
    show StencilCode.size (StencilCode.block pump)=1 from rfl,
    show StencilCode.size (StencilCode.block reload)=1 from rfl,
    show ∀p q,(Burst.cycle p q).length=10 from fun _ _=>rfl,lengthLung,
    show journal.length=19 from rfl]
  unfold finishAt stampAt giveAt returnAt noAt yesAt driveAt mintAt paintAt saveAt bankAt
  omega
#print axioms lineSize

def mask (a:Recipe .rect (2*k) (4*k+1)) (front:List Code) (ex:Exits) (exit:Nat) (rev:Bool):=
  maskPC a front ex exit (.attach rev)

theorem arrange (h:Region prog p (line a p (mask a front ex exit)))
    (e:prog=fullProgram a front ex exit back) (out:ex.edit .rank=returnAt a.tab p)
    (sn:Small b n) (cap:prog.length≤n) (N:Nat) :
    ∃z:FuseROM a b n p N prog,z.front.length+19=finishAt a p:=by
  let T:=a.tab
  have sm:=sn.down cap
  have ca: (fullProgram a front ex exit back).length≤n:=by rw [←e];exact cap
  let f:=anchor (front++Portal.roster front.length exit) (Portal.retry front.length ex)
  let o:=Joined.exits (front++Portal.roster front.length exit).length (Portal.retry front.length ex)
  let g:=Portal.Track.writers a front ex exit++back
  have first (rev:Bool):producer a (headPC front ex exit) rev true≤n:=
    Flow.within (factorPort a f o g rev true) ca
  have rank:FieldCPU.entry a (headPC front ex exit) .rank≤n:=
    Flow.within (corePort a f o g .rank) ca
  have masks (rev:Bool) : mask a front ex exit rev≤n:=
    Flow.within (Portal.Track.placed a front ex exit back (.attach rev)) ca
  unfold line at h
  obtain ⟨ar,h⟩:=h.part (q:=p+8) rfl
  obtain ⟨na,h⟩:=h.part (q:=p+13) rfl
  obtain ⟨pr,h⟩:=h.part (q:=bankAt T p) (by rw [prepSize];exact (Nat.add_assoc (p+13) (lane T) 2).symm)
  obtain ⟨ba,h⟩:=h.part (q:=saveAt T p) (by rw [Bind.span];rfl)
  obtain ⟨sv,h⟩:=h.part (q:=paintAt T p) (by rw [placedLength];rfl)
  obtain ⟨cy,h⟩:=h.part (q:=mintAt T p) rfl
  obtain ⟨mi,h⟩:=h.part (q:=driveAt T p) (by rw [placedLength];rfl)
  obtain ⟨bo,h⟩:=h.part (q:=yesAt T p) (by rw [bodySize];rfl)
  obtain ⟨ye,h⟩:=h.part (q:=noAt T p) (by rw [placedLength];rfl)
  obtain ⟨no,h⟩:=h.part (q:=returnAt T p) (by rw [placedLength];rfl)
  obtain ⟨lu,h⟩:=h.part (q:=giveAt a p) (by rw [lengthLung];rfl)
  obtain ⟨ha,jo⟩:=h.part (q:=stampAt a p) (by rw [placedLength];rfl)
  have end₀:stampAt a p+19≤n:=jo.high cap
  have mid:giveAt a p≤n:=ha.low cap
  let rack:Rack T b n (p+13) (driveAt T p) prog:=
    ⟨paintAt T p,mintAt T p,
      ⟨pr.line sm,ba.line sm,sv.site,sv.low cap,cy.low cap⟩,
      cy.line sm,mi.site,mi.low cap,bo.low cap⟩
  let c:Carriage T b n (p+13) N prog:=
    ⟨driveAt T p,rack,
      ⟨yesAt T p,noAt T p,mask a front ex exit,bo.line sm,
        fun r=>by cases r;exact no.site;exact ye.site,
        fun r=>by cases r;exact (no.low cap).trans (Nat.le_add_right _ _);exact (ye.low cap).trans (Nat.le_add_right _ _),
        fun r=>(masks r).trans (Nat.le_add_right _ _)⟩⟩
  obtain ⟨f₀,t₀,e₀,s₀⟩:=jo
  obtain ⟨f₁,t₁,e₁,s₁⟩:=lu
  have pumpEnd : Site prog (StencilCode.block reload) (f₁.length+len a) f₀.length:=by
    rw [←s₀,←s₁];exact ha.site
  have progEnd :prog=f₁++lung a f₁.length (f₁.length+len a)++t₁:=by rw [←s₁];exact e₁
  have bound : f₁.length+len a≤n:=by rw [←s₁];exact mid
  have done :f₀.length+19≤n:=by rw [←s₀];exact end₀
  exact ⟨⟨f₀,t₀,e₀,ar.line sm,na.line sm,⟨c,front,back,ex,exit,e,fun _=>rfl,first,rank,
    f₁,t₁,out.trans s₁,progEnd,pumpEnd,bound,by omega⟩,done⟩,by rw [←s₀];rfl⟩
#print axioms arrange

def wire (a:Recipe .rect (2*k) (4*k+1)) (p:Nat) (ex:Exits) : Exits:=
  {ex with edit:=fun | .rank=>returnAt a.tab p | t=>ex.edit t}

/-- The dummy list is used only by the assembler to compute offsets and does
not occur in the resulting instruction stream. -/
def dummy (a:Recipe .rect (2*k) (4*k+1)) (p:Nat) (rest:List Code):=
  List.replicate (finishAt a p+rest.length) (Code.ordinary .abort)

def splice (a:Recipe .rect (2*k) (4*k+1)) (front rest:List Code) (ex:Exits) (exit:Nat) :=
  front++line a front.length (mask a (dummy a front.length rest) (wire a front.length ex) exit)++rest

def programAt (a:Recipe .rect (2*k) (4*k+1)) (front rest back:List Code) (ex:Exits) (exit:Nat):=
  fullProgram a (splice a front rest ex exit) (wire a front.length ex) exit back

theorem fixed (a:Recipe .rect (2*k) (4*k+1)) (front rest:List Code) (ex:Exits) (exit:Nat):
    splice a front rest ex exit=
      front++line a front.length (mask a (splice a front rest ex exit) (wire a front.length ex) exit)++rest:=by
  have l:(splice a front rest ex exit).length=(dummy a front.length rest).length:=by
    rw [splice,List.length_append,List.length_append,lineSize,dummy,List.length_replicate]
  have h:mask a (splice a front rest ex exit) (wire a front.length ex) exit =
      mask a (dummy a front.length rest) (wire a front.length ex) exit:=
    funext fun _=>Flow.depend l
  rw [h];rfl

theorem located (a:Recipe .rect (2*k) (4*k+1)) (front rest back:List Code) (ex:Exits) (exit N:Nat)
    (sn:Small b n) (cap:(programAt a front rest back ex exit).length≤n) :
    ∃z:FuseROM a b n front.length N (programAt a front rest back ex exit),
      z.front.length+19=finishAt a front.length:=by
  let W:=splice a front rest ex exit
  have h:W <+: programAt a front rest back ex exit:=by
    unfold programAt fullProgram stationed program executable library anchor
    simp only [List.append_assoc];exact List.prefix_append _ _
  obtain ⟨u,l⟩:=h
  have r:Region (programAt a front rest back ex exit) front.length
      (line a front.length (mask a W (wire a front.length ex) exit)):=by
    refine ⟨front,rest++u,?_,rfl⟩
    have f:=congrArg (fun w=> w++u) (fixed a front rest ex exit)
    exact l.symm.trans (f.trans (List.append_assoc _ _ _))
  exact arrange r (back:=back) rfl rfl sn cap N
#print axioms located

end Layout
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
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

namespace Stage

/-- One forced flush, amortised over width many primitive updates. -/
def flushUnit (a:Recipe .rect (2*k) (4*k+1)) (n:Nat) := flushPrice a n / width n + 1
def flatPrice (a:Recipe .rect (2*k) (4*k+1)) (n:Nat) :=
  448+1034*physical n+commonPrice a n+unitPrice a n+flushUnit a n+(774*physical n+470)
def guardPrice (a:Recipe .rect (2*k) (4*k+1)) (n:Nat) := unitPrice a n+flushUnit a n

theorem flushEnough (a:Recipe .rect (2*k) (4*k+1)) (n:Nat) (hn:0<n) :
    flushPrice a n ≤ width n * flushUnit a n :=by
  have f:=Nat.mod_add_div (flushPrice a n) (width n)
  have m:=Nat.mod_lt (flushPrice a n) (FiveBound.width_pos hn)
  unfold flushUnit
  rw [Nat.mul_add,Nat.mul_one];omega

theorem amortize (a:Recipe .rect (2*k) (4*k+1)) (n lost t w w' old now:Nat)
    (hn:0<n) (loss:2*lost+old≤now) (pay:t*width n + w'+old≤w+1+now) :
    price a n lost t + w'*flushUnit a n + old*guardPrice a n ≤
    flatPrice a n + w*flushUnit a n + now*guardPrice a n :=by
  have h:=localCharge a n lost t
  have h₁:=Nat.mul_le_mul_right (unitPrice a n) loss
  have h₂:=Nat.mul_le_mul_right (flushUnit a n) pay
  have h₃:=Nat.mul_le_mul_left t (flushEnough a n hn)
  rw [Nat.add_mul,Nat.one_mul] at h
  rw [Nat.add_mul] at h₁
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc t] at h₂
  unfold flatPrice guardPrice price
  rw [Nat.mul_add old,Nat.mul_add now]
  omega

theorem earned (a:Recipe .rect (2*k) (4*k+1))
    (en:Enabled a.tab sc inp s) (ch : Charge s i j r name top (physical inp.n) D₁ E₅)
    (pay:t*width inp.n+FiveStore.width U+reward D₁≤FiveStore.width S+1+reward E₅)
    (cost:z≤price a inp.n (marks (physical inp.n) s.line i j).length t) :
    z+FiveStore.width U*flushUnit a inp.n + reward D₁*guardPrice a inp.n ≤
    flatPrice a inp.n + FiveStore.width S*flushUnit a inp.n + reward E₅*guardPrice a inp.n :=by
  have hn:0<inp.n:=by have h:=ch.space;unfold physical at h;omega
  have h:=amortize a inp.n _ _ _ _ _ _ hn (detachments ch (WordOrbit.Packed.high en.legal en.reached).2).2 pay
  omega
#print axioms earned

def commonFactor (a:Recipe .rect (2*k) (4*k+1)) :=
  65*(socketCost 1+costWalk+51)+64*WordField.Gate.factor a.tab+1
def unitFactor (a:Recipe .rect (2*k) (4*k+1)) :=
  2+64*(Tint.load donor+14)+64*StencilEdit.factor a.tab
def coefficient (a:Recipe .rect (2*k) (4*k+1)) (R:Nat) :=
  448+64*1034+commonFactor a+unitFactor a+(R+1048577)+(774*64+470)

theorem flatBound (a:Recipe .rect (2*k) (4*k+1)) (hn:0<n)
    (rect:StencilRepeat.fee a (physical n)≤R*(n*n)):
    flatPrice a n≤coefficient a R*(n*width n) ∧ guardPrice a n≤coefficient a R*(n*width n):=by
  let w:=width n
  let u:=n*w
  have hw:0<w:=FiveBound.width_pos hn
  have hu:n≤u:=Nat.le_mul_of_pos_right _ hw
  have nf:physical n+1≤65*u:=by unfold physical;omega
  have nw:physical n*w=64*u:=Nat.mul_assoc _ _ _
  have bounds : commonPrice a n≤commonFactor a * u:=by
    have h:=Nat.mul_le_mul_right (socketCost 1+costWalk+51) nf
    change (physical n+1)*_+(WordField.Gate.factor a.tab*(physical n*w)+1)≤_
    rw [nw]
    calc
      _ ≤ 65*u*(socketCost 1+costWalk+51)+(WordField.Gate.factor a.tab*(64*u)+u):=by omega
      _ = _ :=by unfold commonFactor;ring
  have unit : unitPrice a n≤unitFactor a*u:=by
    have h:=Nat.mul_le_mul_left (Tint.load donor+14) (show physical n≤64*u from Nat.mul_le_mul_left 64 hu)
    unfold unitPrice
    change 1+_+(StencilEdit.factor a.tab*(physical n*w)+1)≤_
    rw [nw]
    calc
      _ ≤ u+(Tint.load donor+14)*(64*u)+(StencilEdit.factor a.tab*(64*u)+u):=by omega
      _ = _ :=by unfold unitFactor;ring
  have f:flushPrice a n≤(R+1048576)*(n*n):=by
    unfold flushPrice
    rw [show 256*physical n^2=1048576*(n*n) by unfold physical;ring,Nat.add_mul];omega
  have ff: flushUnit a n ≤ (R+1048577)*u:=by
    have x:n≤w*w:=by rw [←Nat.pow_two];exact FiveBound.width_cover n
    have low:flushPrice a n / w ≤ (R+1048576)*u:=by
      apply Nat.le_of_mul_le_mul_right _ hw
      calc
        _ ≤ flushPrice a n:=Nat.div_mul_le_self _ _
        _ ≤ (R+1048576)*(n*n):=f
        _ ≤ (R+1048576)*(n*(w*w)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ x)
        _ = _ :=by unfold u;ring
    unfold flushUnit
    change flushPrice a n/w+1≤_
    rw [Nat.add_mul R 1048577]
    rw [Nat.add_mul R 1048576] at low
    omega
  change flatPrice a n ≤ coefficient a R*u ∧ guardPrice a n≤coefficient a R*u
  have left:448+1034*physical n≤(448+64*1034)*u:=by unfold physical;omega
  have right:774*physical n+470≤(774*64+470)*u:=by unfold physical;omega
  unfold coefficient
  rw [Nat.add_mul _ (774*64+470),Nat.add_mul _ (R+1048577),Nat.add_mul _ (unitFactor a),
    Nat.add_mul _ (commonFactor a)]
  unfold flatPrice guardPrice
  omega
#print axioms flatBound

end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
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

namespace Stage
variable {R₀' L₀':Nat}

def roomPrice (a:Recipe .rect (2*k) (4*k+1)) (inp:Input F P) (w:Nat) :=
  flatPrice a inp.n + w*flushUnit a inp.n + 12*grand inp * guardPrice a inp.n

theorem roomAt (a:Recipe .rect (2*k) (4*k+1)) (hn:0<n) (lost t w e g:Nat)
    (h:2*lost≤e) (l:e≤12*g) (u:t*width n≤w+1+e):
    price a n lost t ≤ flatPrice a n + w*flushUnit a n + 12*g*guardPrice a n:=by
  have h₀:=amortize a n lost t w 0 0 (12*g) hn (by omega) (by omega)
  simpa using h₀

/-- A same-root fusion in the actual instruction list, starting from physical
and signed pre-edit storage and no witness for the new key, rank or orientation.
The ledger must be current, not a hint about future evolution. -/
theorem fuse (C : Codec F f) (weights : Ix b→Word b)
    (en : Enabled a.tab sc inp s)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (arcF : arc s.line i j=.fuse)
    (tr : Tracked inp s D₁) (allocated:WordOrbit.Address.Room inp D₁ top)
    (c:Const H.env) (left:atReg H.env .blk i) (right:atReg H.env .hit j)
    (bl : atReg H.env .blocks R₀') (wi : atReg H.env .width L₀')
    (src:Cargo H.main (physical inp.n) s name top)
    (flags : Flags H.main (physical inp.n) s.line.desk)
    (model : Model s.line name top S)
    (dir : Directory b n D (physical inp.n) X s.line name)
    (st : Start prog inp (pack x X p) n) (disp : Display C x X σ n)
    (buf : Buffer a.tab S (physical inp.n) (width inp.n) D X)
    (head : header a.tab+5≤D) (sp : D+16*physical inp.n≤X.ix (header a.tab+1))
    (image:prog=Layout.programAt a front rest back ex exit) (cap:prog.length≤n)
    (room:Small b (n+roomPrice a inp (FiveStore.width S))) :
    ∃E Z B U cost,
      let z:=n+roomPrice a inp (FiveStore.width S)
      Debit en.reached.authorized.1 D₁ (target s i j) E .edit ∧
      WordOrbit.Address.Room inp E (top+2) ∧ Enabled a.tab sc inp (target s i j) ∧
      Run C (env C inp weights) prog (atPC σ H front.length)
        (.step (state C B (pack x Z (Layout.finishAt a front.length)))) cost ∧
      cost+FiveStore.width U*flushUnit a inp.n+reward D₁*guardPrice a inp.n≤
        flatPrice a inp.n +FiveStore.width S*flushUnit a inp.n+reward E*guardPrice a inp.n ∧
      SealAfter H B (physical inp.n) s i j top R₀' L₀' ∧
      Start prog inp (pack x Z (Layout.finishAt a front.length)) z ∧
      Buffer a.tab U (physical inp.n) (width inp.n) D Z ∧
      Model (s.line.joining i j) (next s i j name top) (top+2) U ∧
      Directory b z D (physical inp.n) Z (s.line.joining i j) (next s i j name top) ∧
      X.ix (header a.tab+1)≤Z.ix (header a.tab+1) ∧
      ∀u,D+16*physical inp.n≤u→u<X.ix (header a.tab+1)→Z.ix u=X.ix u:=by
  obtain ⟨r,E,step,fit,post,ch⟩:=charged en tr allocated model.toIndexed meet same arcF
  have limit:reward E≤12*grand inp:=by obtain ⟨_,v⟩:=step.next;exact v.rewardBound
  have loss:= (detachments ch (WordOrbit.Packed.high en.legal en.reached).2).2
  have hn:0<inp.n:=by have h:=ch.space;unfold physical at h;omega
  have bound (t:Nat) (ht:t*width inp.n≤FiveStore.width S+1+reward E):
      price a inp.n (marks (physical inp.n) s.line i j).length t≤roomPrice a inp (FiveStore.width S):=
    roomAt a hn _ _ _ _ _ (by omega) limit ht
  have placed : ∃z:FuseROM a b n front.length (physical inp.n) prog,z.front.length+19=Layout.finishAt a front.length:=by
    subst prog
    exact Layout.located a front rest back ex exit _ dir.cap cap
  obtain ⟨rom,pos⟩:=placed
  obtain ⟨Z,B,U,t,cost,path,bill,paid,se,pre,bf,u,dr,high,keep⟩:=
    execute C weights en ch meet same arcF tr step c left right bl wi src flags model dir st disp buf head sp rom
      (fun t h=>room.down (Nat.add_le_add_left (bound _ h) _))
  rw [pos] at path pre
  have le:=Nat.add_le_add_left (bound t (by omega)) n
  exact ⟨E,Z,B,U,cost,step,fit,post,path,earned a en ch paid bill,se,
    Track.startAt pre le ((show Layout.finishAt a front.length≤n by rw [←pos];exact rom.endAt).trans
      (Nat.le_add_right _ _)),bf,u,up dr (fun _ _=>rfl) le room,high,keep⟩
#print axioms fuse
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
