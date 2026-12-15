import WordReleaseLift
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
open FieldCPU.Seal (kept)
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

namespace Wire
open Stage.Layout (Region placedLength)
open WordAudit.Schur.Scratch (slot Saved Alias)
open WordField.Gate (blockCmd)
open WordRAM.Native.Consult.Track.Flow (seek)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200
variable {r₁ c₁ pre₁ e₁ l₁:Nat}
open _root_.WordRAM.Native.Consult.Track.Flow.Fuse.Stage (unitCap flushUnit fees)
local notation "NN" => physical inp.n
local notation "WW" => width inp.n
local notation "DD" => directory a.tab inp.n
local notation "HH" => header a.tab
variable {s₀:Frontline F P} {mask₀:Nat→Bool} {t₀ b₀ key₀ count₀ count₁:Nat}


theorem pump (sc:Scalars P) (C:Codec F f) (H:File b) (weights:Ix b→Word b)
    (y:Rig X T N D top 0 Ω J₀') (key:X.ix (Pane.address D N top)=l)
    (site:Site prog Pick.code p q)
    (st:Start prog inp (pack x X p) n) (buf:Buffer T S N w D X)
    (space:top≤N) (hq:q≤n) (room:Small b (n+Pick.tariff N)):
    ∃Z t,Run C (env C inp weights) prog (state C H (pack x X p)) (.step (state C H (pack x Z q))) t ∧
      t≤Pick.tariff N ∧ Rig Z T N D top l Ω J₀' ∧ Start prog inp (pack x Z q) (n+t) ∧
      Buffer T S N w D Z ∧ ∀j,j≠15→j≠24→Z.ix j=X.ix j:=by
  have low:31≤header T:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have v:=y.src
  have m:=y.mid
  have t:=y.low
  have lane:=y.lane
  unfold WordField.Painter.base at lane
  obtain ⟨Z,run,hit,mem,eq⟩:=Pick.motion X top y.lim (by omega)
  rw [show X.ix 16+3*top=Pane.address D N top by unfold Pane.address;omega,key] at hit
  have room₀:=y.room
  have rig:Rig Z T N D top l Ω J₀':=by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,hit,?_,?_⟩
    · rw [eq _ (by decide) (by decide)];exact y.low
    · rw [eq _ (by decide) (by decide),eq _ (by decide) (by decide)];exact y.mid
    · rw [eq _ (by decide) (by decide),eq _ (by decide) (by decide)];exact y.src
    · rw [eq _ (by decide) (by decide)];exact y.lane
    · rw [eq _ (by decide) (by decide),eq _ (by omega) (by omega)];exact y.room
    · rw [eq _ (by decide) (by decide)];exact y.cap
    · rw [eq _ (by decide) (by decide)];exact y.lim
    · rw [eq _ (by decide) (by decide)];exact y.tip
    rw [eq _ (by decide) (by decide)];exact y.bud
  have keep:Buffer T S N w D Z:=Arena.preserve buf
    (fun i pin=>eq _ (by unfold pinned at pin;omega) (by unfold pinned at pin;omega)) mem
  obtain ⟨front,back,pr,ep⟩:=site
  rw [pr,ep] at st
  obtain ⟨u,le,pre,path⟩:=FieldCPU.run sc C H weights front back q run st
    (room.down (by unfold Pick.tariff;omega))
  rw [←pr,←ep] at path
  rw [←pr] at pre
  exact ⟨Z,_,path,by unfold Pick.tariff;omega,rig,Track.startAt pre (by omega) (by omega),keep,eq⟩

#print axioms pump

theorem askGrow (fixed:Const H.env) (saved:Alias H.main s₀ name)
    (ml:i∈s₀.desk.shelf.axes) (mr:j∈s₀.desk.shelf.axes)
    (parent:get H.main .gram 27 31 3=i) (mouth:get H.main .gram 27 31 6=j)
    (dir:get H.main .gram 8 14 i=if rev then 1 else 0)
    (high:get H.main .gram 13 0 6=top):
    let J:=spec (.attach rev mask₀ i j r c)
    Values H (name J.row) (name J.col) 0 rev leanFeed ∧ Ask H freshHigh top:=by
  intro J
  have left:=askPhysical fixed saved (i:=3) (by decide) parent ml
  have right:=askPhysical fixed saved (i:=6) (by decide) mouth mr
  have face:Ask H side (if rev then 1 else 0):=by
    apply fetchKey fixed (askSlot fixed (i:=3) (by decide) parent) (by decide)
    cases rev <;> exact dir
  have item:Ask H .zero 0:=fun _ _=>Reads.zero
  refine ⟨⟨?_,?_,item,?_⟩,?_⟩
  · intro G f
    cases rev
    · exact (face G f).yes (left G f)
    exact (face G f).no (by decide) (right G f)
  · intro G f
    cases rev
    · exact (face G f).yes (right G f)
    exact (face G f).no (by decide) (left G f)
  · intro G f
    cases rev
    · exact (face G f).yes (.reg (f.keep fixed).one)
    exact (face G f).no (by decide) .zero
  intro G f
  have cfg:=f.keep fixed
  rw [f.main,←high]
  exact ⟨_,.load (cfg.literal _ (by decide)) .zero (cfg.literal _ (by decide)),by decide⟩

theorem growRun (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b)
    (site:Region prog p (liftAt a p ret)) (endAt:ret≤n) (fits:prog.length≤n)
    (law:inp.Legal) (st:Start prog inp (pack x X p) n)
    (buf:Buffer a.tab S NN WW DD X) (height:DD+16*NN≤X.ix (HH+1))
    (dir:Directory b n DD NN X dst Ω) (cap:top+2≤NN)
    (len:dst.desk.shelf.axes.length≤NN) (small:∀i∈dst.desk.shelf.axes,i<NN)
    (sp:src.desk.shelf.Sparse) (model:Model src name top S)
    (ag:Agree src dst name Ω top (top+2))
    (act:Change src dst (.attach rev mask₀ i j r c) [])
    (ok:Safe src dst (spec (.attach rev mask₀ i j r c)))
    (fit:WordField.Painter.Fits dst Ω NN (spec (.attach rev mask₀ i j r c)) (.attach rev) top l)
    (row:Ω r=top) (col:Ω c=top+1) (key:X.ix (Pane.address DD NN top)=l)
    (fixed:Const H.env) (flag:Ask H hot 0)
    (read:Values H (name (spec (.attach rev mask₀ i j r c)).row)
      (name (spec (.attach rev mask₀ i j r c)).col) 0 rev leanFeed)
    (value:Ask H freshHigh top)
    (room:Small b (n+(FiveStore.width S*flushUnit a inp.n+budget a inp.n))):
    ∃Z G U cost,Run C (env C inp weights) prog (state C H (pack x X p))
      (.step (state C G (pack x Z ret))) cost ∧
      cost+FiveStore.width U*flushUnit a inp.n≤FiveStore.width S*flushUnit a inp.n+budget a inp.n ∧
      Hold H G ∧ Start prog inp (pack x Z ret) (n+cost) ∧
      Buffer a.tab U NN WW DD Z ∧ Model dst Ω (top+2) U ∧
      X.ix (HH+1)≤Z.ix (HH+1) ∧
      ∀j,DD+11*NN≤j→j<X.ix (HH+1)→Z.ix j=X.ix j:=by
  let q:=p+2+rigLen a.tab
  let u:=q+fetchKeyLen a true
  have sn:=room.down (Nat.le_add_right n _)
  have pos:0<inp.n:=Nat.le_trans law.1 law.2.1
  have head:Small b (HH+5):=by
    have y:=dir.hi
    apply sn.down
    unfold directory at y
    omega
  unfold liftAt at site
  obtain ⟨probe,v⟩:=site.part (q:=p+2) rfl
  obtain ⟨loc,h⟩:=v.part (q:=q) (congrArg (Nat.add (p+2)) (leanSpan _ _ _ _))
  obtain ⟨left,right⟩:=h.part (q:=u) (congrArg (Nat.add q) (fetchKeySpan _ _ _ _))
  have arm:Region prog (if rev then q else u) (fetchKeyAt a rev (if rev then q else u) ret):=by
    cases rev
    · exact right
    exact left
  let J:=spec (.attach rev mask₀ i j r c)
  have mt:J.tipSlot Ω=top:=by unfold J;cases rev <;>exact row
  have mb:J.budSlot Ω=top+1:=by unfold J;cases rev <;>exact col
  have names:∀l∈dst.desk.shelf.axes,Ω l<NN:=fun _ ml=>Nat.lt_of_lt_of_le (ag.lt _ ml) cap
  have earlier:∀l∈src.desk.shelf.axes,name l<NN:=fun _ ml=>Nat.lt_of_lt_of_le (model.lt _ ml) (by omega)
  have rc:=sp.2 _ _ ok.pivot
  obtain ⟨U,trace,book⟩:=WordField.Gate.execute model sp ag act WW
  obtain ⟨_,t,pay,debit⟩:=trace.width buf.small
  obtain ⟨T,t₁,t₂,first,rest,rfl⟩:=splitRun pay
  change FiveStoreBudget.run _ _ []=_ at rest
  simp only [FiveStoreBudget.run,Option.some.injEq,Prod.mk.injEq] at rest
  obtain ⟨rfl,rfl⟩:=rest
  rw [Nat.add_zero] at debit
  have price:=(amortized (r:=FiveStore.width T) (w:=FiveStore.width S) (t:=t₁) a pos
    (by change t₁*WW+FiveStore.width T≤FiveStore.width S+(1+2*0) at debit;omega)).2
  unfold growFee at price
  have free:=cheaper NN
  have low:30<DD+9*NN:=by have:=StencilQuiet.low a.tab;unfold directory;omega
  have rigRoom:Small b (n+chargeRig NN):=by
    apply room.down
    unfold Bind.rate at price free
    omega
  obtain ⟨v₀,ini,small₀⟩:=face (C:=C) (I:=env C inp weights) (rev:=true) (σ:=lower b C (pack x X p))
    (probe.line (sn.down fits)) flag (G:=H) ⟨rfl,rfl,fun _ _=>rfl⟩
  have vp:=lowerDisplay (dest:=p+2) C st sn
  obtain ⟨Y,G,w,path,bnd,hold,st₀,bf,rig,mr,mc,keep,_⟩:=
    Bind.bound (I:=env C inp weights) (J₀':=J) (Ω:=Ω) vp fixed buf height low st head
      (loc.line (sn.down fits)) (idx_eq (sn.down (loc.low fits))) read
      (earlier _ (List.mem_append_left _ rc.1)) (earlier _ (List.mem_append_right _ rc.2))
      (Nat.zero_le _) value cap mt mb (arm.low fits) rigRoom
  let vpc:=(if rev then q else u)+(StencilCode.size Pick.code+1)
  obtain ⟨pumpAt,newArm⟩:=arm.part (q:=vpc) (congrArg (Nat.add _) (placedLength _ _ _))
  have oldKey:Y.ix (Pane.address DD NN top)=l:=by
    rw [keep _ (by have:=dir.lo;unfold Pane.address;omega),key]
  obtain ⟨L,v,path₂,fee₂,rig₂,st₂,bf₂,stay⟩:=pump sc C G weights rig oldKey pumpAt.site st₀ bf
    (by omega) (newArm.low fits) (room.down (by omega))
  have retain (i:Nat) (le:31≤i):L.ix i=X.ix i:=(stay i (by omega) (by omega)).trans (keep _ le)
  have visible:=WordContactView.directory (Y:=L) dir names small len (fun i lo _=>retain i (by have:=dir.lo;omega))
  have raised:Directory b (n+v) DD NN L dst Ω:=by
    refine ⟨visible.lo,visible.hi.trans (by omega),room.down (by omega),?_,visible.absent,visible.ptr,visible.list⟩
    intro i mi
    have h:=visible.hdr i mi
    exact ⟨h.base,h.endAt.trans (by omega),h.cap,h.block,h.row,h.label,h.limit.trans (by omega)⟩
  obtain ⟨Z,t',go,cost,bz,sz,grow,same⟩:=rank sc C G weights newArm (by omega) (by omega) sp model
    ag cap ok fit bf₂ raised rig₂ ((stay 22 (by decide) (by decide)).trans mr)
    ((stay 23 (by decide) (by decide)).trans mc) st₂ first (room.down (by omega))
  have guard:=retain (HH+1) (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)
  rw [guard] at grow
  refine ⟨Z,G,T,v₀+(w+(v+t')),ini.append (path.append (path₂.append go)),by omega,hold,
    Track.startAt sz (by omega) (by omega),bz,book,grow,?_⟩
  intro j lo hi
  rw [same _ lo (by omega),retain _ (by have:=dir.lo;omega)]

#print axioms askGrow
#print axioms growRun
end Wire
end Fuse
end Flow
end WordRAM.Native.Consult.Track
