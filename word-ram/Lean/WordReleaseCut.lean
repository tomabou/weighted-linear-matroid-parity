import WordReleaseIron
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

theorem cutRun (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b)
    (site:Region prog p (cutAt a p ret)) (endAt:ret≤n) (fits:prog.length≤n)
    (law:inp.Legal) (st:Start prog inp (pack x X p) n)
    (buf:Buffer a.tab S NN WW DD X) (height:DD+16*NN≤X.ix (HH+1))
    (dir:Directory b n DD NN X src name) (cap:top≤NN)
    (len:src.desk.shelf.axes.length≤NN) (small:∀i∈src.desk.shelf.axes,i<NN)
    (sp:src.desk.shelf.Sparse) (model:Model src name top S)
    (sub:∀l,live dst l→live src l)
    (act:Change src dst (.openAt i j) [d])
    (pivot:src.desk.shelf.M i j≠0) (retire:live src d)
    (fixed:Const H.env) (saved:Alias H.main src name)
    (row:get H.main .gram 27 31 1=i) (col:get H.main .gram 27 31 2=j) (stalk:get H.main .gram 27 31 7=d)
    (room:Small b (n+(FiveStore.width S*flushUnit a inp.n+budget a inp.n))):
    ∃Z G U cost,Run C (env C inp weights) prog (state C H (pack x X p))
      (.step (state C G (pack x Z ret))) cost ∧
      cost+FiveStore.width U*flushUnit a inp.n≤FiveStore.width S*flushUnit a inp.n+budget a inp.n ∧
      Hold H G ∧ Start prog inp (pack x Z ret) (n+cost) ∧
      Buffer a.tab U NN WW DD Z ∧ Model dst name top U ∧
      X.ix (HH+1)≤Z.ix (HH+1) ∧
      ∀j,DD+11*NN≤j→j<X.ix (HH+1)→Z.ix j=X.ix j:=by
  let pc:=p+rigLen a.tab
  let q:=pc+armLen a .release
  let r:=q+rimLen a false
  have sn:=room.down (Nat.le_add_right n _)
  have pos:0<inp.n:=Nat.le_trans law.1 law.2.1
  have min:2≤NN:=by unfold physical;omega
  
  have head:Small b (HH+5):=by
    have y:=dir.hi
    apply sn.down
    unfold directory at y
    have v:=StencilQuiet.low a.tab
    omega
  unfold cutAt at site
  obtain ⟨loc,w⟩:=site.part (q:=pc) (congrArg (Nat.add p) (cutRigSpan _ _ _ _))
  obtain ⟨arm,g⟩:=w.part (q:=q) (congrArg (Nat.add pc) (armSpan _ _ _ _))
  obtain ⟨pos₁,pos₂⟩:=g.part (q:=r) (congrArg (Nat.add q) (rimSpan _ _ _ _))
  have names:∀l∈src.desk.shelf.axes,name l<NN:=fun _ ml=>Nat.lt_of_lt_of_le (model.lt _ ml) cap
  have read:=askCut fixed saved row col pivot sp
  have rc:=sp.2 _ _ pivot
  let J:=spec (.openAt i j)
  obtain ⟨U,trace,book⟩:=WordField.Return.execute model sub act WW
  obtain ⟨_,t,pay,debit⟩:=trace.width buf.small
  obtain ⟨T,t₁,t₂,first,rest,rfl⟩:=splitRun pay
  have price:=(amortized a pos debit).1
  rw [cutSplit] at price
  have value:Ask H .zero 0:=fun _ _=>Reads.zero
  have low:30<DD+9*NN:=by have:=StencilQuiet.low a.tab;unfold directory;omega
  have rigRoom:Small b (n+chargeRig NN):=by
    apply room.down
    unfold RootBind.rate at price
    omega
  have vp:=lowerDisplay (dest:=p) C st sn
  obtain ⟨Y,G,c,path,bnd,hold,st₀,bf,rig,mr,mc,keep,_⟩:=
    RootBind.bound (I:=env C inp weights) (J₀':=J) (Ω:=name) vp fixed buf height low st head
      (loc.line (sn.down fits)) (idx_eq (sn.down (loc.low fits))) read
      (names i (List.mem_append_left _ rc.1)) (names j (List.mem_append_right _ rc.2))
      (Nat.zero_le _) value min rfl rfl (arm.low fits) rigRoom
  have visible:=WordContactView.directory (Y:=Y) dir names small len
    (fun i lo _=>keep i (by have:=dir.lo;omega))
  have allowed:Safe src src J:=⟨pivot,by intro h;contradiction⟩
  have enough:WordField.Painter.Fits src name NN J .release 0 0:=by
    refine ⟨⟨rfl,?_⟩,rfl,rfl⟩
    intro l ml
    have lt:=names l ml
    simp [Job.mode,WordField.Painter.choose,Nat.not_lt_of_ge (Nat.le_of_lt lt),J,spec]
  obtain ⟨Z,t',go,cost,bz,sz,grow,same⟩:=rank sc C G weights arm (pos₁.low fits) fits sp model
    (Agree.start model.toIndexed) cap allowed enough bf visible rig mr mc st₀ first (room.down (by omega))
  have ask:=askPhysical fixed saved (i:=7) (by decide) stalk retire
  have ask':Ask G (physicalAt 7) (name d):=fun _ w=>ask _ (hold.trans w)
  obtain ⟨Z',G',z,last,le,h,stop,table,frame⟩:=rimPair sc C weights ask' (hold.keep fixed)
    (names d retire) sz bz rest pos₁ pos₂ (by omega) (by omega) (room.down (by omega))
  have guard:=keep (HH+1) (by unfold header RollRowRoute.fence RollRowRoute.bank;omega)
  rw [guard] at grow
  refine ⟨Z',G',U,c+(t'+z),path.append (go.append last),by omega,hold.trans h,
    Track.startAt stop (by omega) (by omega),table,book,grow.trans frame.base,?_⟩
  intro j lo hi
  rw [frame.free _ (by omega) (by omega),same _ lo (by omega),keep _ (by have:=dir.lo;omega)]
#print axioms cutRun
end Wire
end Fuse
end Flow
end WordRAM.Native.Consult.Track
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver front back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt front t

variable {ticket:Pocket F P}


open WordOrbit.Stamp (Patch Birth)
open RebuildMove (bud)
open WordClockMin (hgt role o bid)
variable {B:RebuildLive.State F (ParityPrice.Lex P)} {g r:Nat} {mk:k∈B.w.keys}


open Alarm (Quote Ground ReadyClock)
open Alarm.TriggerBit (Operands Holds branch branchAt)
open WordOrbit.Address (axes)
open Stitch (Resident)
open Virtual.Feed (Credits Slots)
open WordAudit.Clock.Cuts (launch)
open Chrono.Relay.Wing (Began)
variable {m R L K:Nat} {V V':WordRAM.Store} {M M':Nat→Int} {dec:Coord→Option Nat}
    {z y:Sheet F P} {buf₀:Nat→Nat→Int} {arg:Virtual.Feed.Map}
    {ac:Ready sc u x} {de ed:PortLedger.Record} {bill:Bill} {prior:Mem b}

open Chrono.Relay (Panel Live)
open Chrono.Relay.Wing (SavedDims Payload enter enterAt)
open Salary.Roster.Journal (Placed)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
variable {Y J:File b} {birth:Birth F P} {paid:Bool}

open WordAudit.Pairs.Build (Arms)
open WordAudit.Foreign.Weave (response)
open PortController (grand)
local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log
variable {i:Nat}

open Chrono.Tint.Photo (Taken)
open Repair.Reseat (notClock)
open Bias.Pay.Cycle (ArchiveFrame Rooted)
open WordRAM.Native.Centers (Intact)
open Bias.Pay (Current Pool)

open ParityUnits ParitySenderTrack
open Chrono (block)
open Chrono.Double (Valid)
variable {a:Desk F P} {U₀:Units a.s.g Nat} {l₀:List Nat}

open Chrono (touched)
open Ingest (bit dir)


namespace Layer
open WordField (Change live)
open WordField.Return (reduced)
open WordRAM.Native.Consult.Track.Flow.Fuse.Wire (cutAt budget cutRun)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage.Layout (Region)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (flushUnit)
open StencilStartup (directory)
open StencilPort (header)
open FiveBound (width)
open RollKernel (Recipe)
open WordOrbit.Address (advance fresh)
variable {ℓ:Nat} {recipe:Recipe .rect (2*ℓ) (4*ℓ+1)}
local notation "DR" => Prod.fst (x.book.link k)
local notation "DC" => Prod.snd (x.book.link k)
local notation "DY" => x.book.stalk k
local notation "DD" => directory recipe.tab u.n
local notation "WW" => FiveBound.width u.n
local notation "HH" => StencilPort.header recipe.tab

noncomputable def priorTo (r:Realized sc u x k tx) (δ:ParityPrice.Lex P) (hot:Bool):Frontline F P:=
  let z:=zed r δ
  if hot then reduced z.desk z.mark (plan r δ).fork z.pool else z

theorem cut (C:Codec F f) (weights:Ix b→Word b)
    (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (site:Region prog p (cutAt recipe p ret)) (endAt:ret≤n) (fits:prog.length≤n)
    (law:u.Legal) (st:Start prog u (pack ctrl U p) n)
    (buf:Buffer recipe.tab S nn WW DD U) (height:DD+16*nn≤U.ix (HH+1))
    (dir:Pane.Directory b n DD nn U X₀ name) (cap:top≤nn)
    (len:(X₀).desk.shelf.axes.length≤nn) (small:∀i∈axes x.pre,i<nn)
    (model:WordField.Model X₀ name top S)
    (fixed:Const H.env) (saved:Scratch.Alias H.main X₀ name)
    (key:Scratch.Saved H.main x k P₀ (wayPoint r δ).2 (wayPoint r δ).1)
    (room:Small b (n+(FiveStore.width S*flushUnit recipe u.n+budget recipe u.n))):
    ∃Z G T cost,Native.Run C (env C u weights) prog (state C H (pack ctrl U p))
      (.step (state C G (pack ctrl Z ret))) cost ∧
      cost+FiveStore.width T*flushUnit recipe u.n≤FiveStore.width S*flushUnit recipe u.n+budget recipe u.n ∧
      Consult.Track.Flow.Hold H G ∧ Start prog u (pack ctrl Z ret) (n+cost) ∧
      Buffer recipe.tab T nn WW DD Z ∧ WordField.Model (priorTo r δ ticket.result.spent) name top T ∧
      U.ix (HH+1)≤Z.ix (HH+1) ∧
      ∀j,DD+11*nn≤j→j<U.ix (HH+1)→Z.ix j=U.ix j:=by
  obtain ⟨sub,pivot,live₀,_,cold,hot⟩:=debit r event old
  have action:Change X₀ (priorTo r δ ticket.result.spent) (.openAt DR DC) [DY]:=by
    unfold priorTo
    dsimp only
    split
    · exact hot
    exact cold
  have sub₀:∀l,live (priorTo r δ ticket.result.spent) l→live X₀ l:=by
    unfold priorTo
    dsimp only
    split <;>exact sub
  exact cutRun sc C weights site endAt fits law st buf height dir cap len small
    r.pre.state.mounted.st.armed.ready.live.sparse model sub₀ action pivot live₀
    fixed saved key.row key.col key.stalk room

#print axioms cut
end Layer
end WordAudit.Schur
