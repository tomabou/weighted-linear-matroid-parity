import WordGrowCache
import WordGrowDebit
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


namespace Warm
open _root_.WordRAM.Native.Consult.Track.Flow.Fuse.Stage.Layout (Region placedLength bankAt saveAt paintAt mintAt driveAt yesAt noAt returnAt giveAt stampAt mask wire prepSize bodySize)
structure ROM (a:Recipe .rect (2*k) (4*k+1)) (b n pc N:Nat) (prog:List Code) where
  front : List Code
  tail : List Code
  layout : prog=front++warmJournal++tail
  arm : Lines b pc Neck.setup prog
  names : Lines b (pc+8) Neck.obtainNames prog
  control : Board a b n (pc+13) front.length N prog
  endAt : front.length+20≤n

def finishAt (a:Recipe .rect (2*k) (4*k+1)) (p:Nat):=stampAt a p+20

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
    (FieldCPU.place (StencilCode.block reload) (giveAt a p) (stampAt a p) ++ warmJournal)))))))))))

theorem lineSize (a:Recipe .rect (2*k) (4*k+1)) (p:Nat) (mask:Bool→Nat):
    p+(line a p mask).length=finishAt a p:=by
  simp only [line,List.length_append,show Neck.setup.length=8 from rfl,show Neck.obtainNames.length=5 from rfl,
    prepSize,Bind.span,show byPointer.length=10 from rfl,placedLength,
    show StencilCode.size (StencilCode.block savePair)=2 from rfl,bodySize,
    show StencilCode.size (StencilCode.block pump)=1 from rfl,
    show StencilCode.size (StencilCode.block reload)=1 from rfl,
    show ∀p q,(Burst.cycle p q).length=10 from fun _ _=>rfl,lengthLung,
    show warmJournal.length=20 from rfl]
  unfold finishAt stampAt giveAt returnAt noAt yesAt driveAt mintAt paintAt saveAt bankAt
  omega
#print axioms lineSize

theorem arrange (h:Region prog p (line a p (mask a front ex exit)))
    (e:prog=fullProgram a front ex exit back) (out:ex.edit .rank=returnAt a.tab p)
    (sn:Small b n) (cap:prog.length≤n) (N:Nat) :
    ∃z:ROM a b n p N prog,z.front.length+20=finishAt a p:=by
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
  have end₀:stampAt a p+20≤n:=jo.high cap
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
  have done :f₀.length+20≤n:=by rw [←s₀];exact end₀
  exact ⟨⟨f₀,t₀,e₀,ar.line sm,na.line sm,⟨c,front,back,ex,exit,e,fun _=>rfl,first,rank,
    f₁,t₁,out.trans s₁,progEnd,pumpEnd,bound,by omega⟩,done⟩,by rw [←s₀];rfl⟩
#print axioms arrange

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
    ∃z:ROM a b n front.length N (programAt a front rest back ex exit),
      z.front.length+20=finishAt a front.length:=by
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


namespace Joint
open _root_.WordRAM.Native.Consult.Track.Flow.Fuse.Stage.Joint (switch exits book assembled)
variable {e:Exits} {out:Nat} {extra:List Code}
def code (a:Recipe .rect (2*k) (4*k+1)) (front rest extra back:List Code)
    (ex e:Exits) (exit out resume:Nat):=
  let f:=programAt a front rest [] ex exit
  let o:=exits a.tab f.length e
  fullProgram a (book a f extra o out front.length resume) o out back

structure Placed (a:Recipe .rect (2*k) (4*k+1)) (b n:Nat) (prog front rest back:List Code)
    (ex:Exits) (exit out resume q:Nat) (d:List Code) (o:Exits) :Prop where
  fuse:∃tail,prog=programAt a front rest tail ex exit
  direct:prog=fullProgram a d o out back
  names:Lines b q unpack prog
  select:Lines b (q+5) (Flow.block a d o out (q+5) front.length) prog
  afterRank:Lines b (o.edit .rank) (renew (o.edit .rank) resume) prog
  inside:Inside a d o out n
  before:front <+: prog
  landing:Region prog (finishAt a front.length) rest

theorem append (a:Recipe .rect (2*k) (4*k+1)) (front rest tail:List Code) (ex:Exits) (exit:Nat):
    programAt a front rest [] ex exit ++ tail = programAt a front rest tail ex exit:=by
  unfold programAt fullProgram stationed program executable library anchor
  simp only [List.append_assoc,List.append_nil]

theorem place (a:Recipe .rect (2*k) (4*k+1)) (front rest extra back:List Code)
    (ex e:Exits) (exit out resume:Nat) (sn:Small b n)
    (cap:(code a front rest extra back ex e exit out resume).length≤n):
    let f:=programAt a front rest [] ex exit
    let o:=exits a.tab f.length e
    let d:=book a f extra o out front.length resume
    Placed a b n (code a front rest extra back ex e exit out resume)
      front rest back ex exit out resume f.length d o:=by
  intro f o d
  let z:=code a front rest extra back ex e exit out resume
  have u:d <+: z:=by
    change d <+: fullProgram a d o out back
    unfold fullProgram stationed program executable library anchor
    simp only [List.append_assoc];exact List.prefix_append _ _
  obtain ⟨t,ht⟩:=u
  let h:=unpack ++ (Flow.block a d o out (f.length+5) front.length ++
    (renew (switch a.tab f.length) resume ++ extra))
  have parts:z=f++h++t:=ht.symm.trans (congrArg (fun x=>x++t) (assembled a f extra o out front.length resume))
  have region:Region z f.length h:=⟨f,t,parts,rfl⟩
  unfold h at region
  obtain ⟨names,region⟩:=region.part (q:=f.length+5) rfl
  obtain ⟨select,r⟩:=region.part (q:=o.edit .rank) (by rw [lengthBlock];rfl)
  obtain ⟨renewed,_⟩:=r.part (q:=o.edit .rank+25) rfl
  have sm:Small b z.length:=sn.down cap
  have eq:z=programAt a front rest (h++t) ex exit:=
    parts.trans ((List.append_assoc _ _ _).trans (append a front rest (h++t) ex exit))
  have splice:splice a front rest ex exit <+: z:=by
    rw [eq]
    unfold programAt fullProgram stationed program executable library anchor
    simp only [List.append_assoc];exact List.prefix_append _ _
  obtain ⟨u,hp⟩:=splice
  refine ⟨⟨_,eq⟩,rfl,names.line sm,select.line sm,renewed.line sm,
    interior a d back o out cap (renewed.low cap),?_,?_⟩
  · change front <+: z
    rw [←hp];unfold splice
    simp only [List.append_assoc];exact List.prefix_append _ _
  exact ⟨front++line a front.length
      (Layout.mask a (dummy a front.length rest) (wire a front.length ex) exit),
    u,hp.symm,by rw [List.length_append,lineSize]⟩
#print axioms place

end Joint
end Warm
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
