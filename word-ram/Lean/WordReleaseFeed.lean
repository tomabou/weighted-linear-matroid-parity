import WordReleaseFinal
import WordClockTransientCommit
import WordHighRooted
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
local notation "p₀" => parent X w k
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

def ReadFrame (A B:File b):Prop:=
  ∀p i j,Small b p→Small b i→Small b j→notClock p i j→
    get B.main .gram p i j=get A.main .gram p i j

theorem ReadFrame.row {p j:Nat} (d:ReadFrame H Y) (sz:Small b 66)
    (sp:p≤66) (sj:j≤66) (ok:∀i,notClock p i j) (i:Nat):
    get Y.main .gram p i j=get H.main .gram p i j:=by
  have sm:Small b (WordRAM.idx b i).val:=(WordRAM.idx b i).isLt
  have eq:WordRAM.idx b (WordRAM.idx b i).val=WordRAM.idx b i:=Fin.ext (idx_eq sm)
  have r:=d p _ j (sz.down sp) sm (sz.down sj) (ok _)
  unfold WordRAM.get at r;rw [eq] at r;exact r

theorem ReadFrame.archive (d:ReadFrame H Y) (sz:Small b 66):ArchiveFrame H Y:=by
  intro k hk i
  exact d.row sz (by decide) (by omega) (by intro;unfold notClock;omega) i

theorem ReadFrame.snapshot (d:ReadFrame H Y) (sz:Small b 66)
    (tk:Taken H.main x N):Taken Y.main x N:=by
  have g (i j:Nat):get Y.main .gram 28 i j=get H.main .gram 28 i j:=by
    have sm:Small b (WordRAM.idx b i).val:=(WordRAM.idx b i).isLt
    have eq:WordRAM.idx b (WordRAM.idx b i).val=WordRAM.idx b i:=Fin.ext (idx_eq sm)
    have sn:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
    have ez:WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j:=Fin.ext (idx_eq sn)
    have r:=d 28 _ _ (sz.down (by decide)) sm sn (by unfold notClock;omega)
    unfold WordRAM.get at r;rw [eq,ez] at r;exact r
  exact ⟨⟨fun i m=>(g _ _).trans (tk.plus _ m),fun i m=>(g _ _).trans (tk.idle _ m),
    fun i m=>(g _ _).trans (tk.mark _ m),fun i m _ u v=>(g _ _).trans (tk.prev i m _ u v)⟩,
    fun i m=>(g _ _).trans (tk.present _ m)⟩

structure Continuation (sc:Scalars P) (u:Input F P) (x:Sheet F P) (h:Mem b) (N:Nat)
    (V:WordRAM.Store) (M:Nat→Int) (dec:Coord→Option Nat) (m:Nat) (arg:Virtual.Feed.Map):Prop where
  read:Priced sc u x h V M dec m arg
  sender:∀i,role x i=.plus→Alarm.Label sc (Ground u) V M dec (m+1) (arg.full i) (WordOrbit.Raw.offset x i)
  sig:∀i,role x i=.plus→get h .gram 13 (i+1) 1=arg.full i
  photo:Taken h x N

theorem previous (en:Enabled t sc u x) (step:Debit ac de y ed bill) (ticks:bill.ticks=1)
    (st:Slots H.main N m x arg) (credit:Credits sc u z x buf₀ V M dec m arg)
    (frame:ReadFrame H Y) (sz:Small b 66) (sn:Small b N)
    (origin:get Y.main .gram 13 0 1=m)
    (old:Intact V M m V' M') (tk:Taken H.main x N):
    Continuation sc u x Y.main N V' M' dec m arg:=by
  obtain ⟨_,_,trail,_⟩:=Clock.Bind.cleared en step ticks
  have row (i:Nat) (hi:i<N) (j:Nat) (hj:j≤2):=
    frame 13 (i+1) j (sz.down (by decide)) (sn.down hi) (sz.down (by omega)) (by unfold notClock;omega)
  refine ⟨oldPrices st credit ac trail.structural.1 (fun i hi=>row i hi 2 (by decide)) origin old,
    fun i a=>old.label (Nat.le_succ _) (credit.sender i a).1,?_,frame.snapshot sz tk⟩
  intro i plus
  have mi:=ac.state.mounted.st.armed.ready.live.live plus
  exact (row i (st.bound _ mi).1 1 (by decide)).trans (st.send _ mi plus).2

theorem Finished.archive (out:Finished H Y N x y k R L birth paid) (sz:Small b 66):ArchiveFrame H Y:=
  fun j _ i=>out.rest 13 (sz.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) i j

theorem Finished.root (out:Finished H Y N x y k R L birth paid) (sz:Small b 66)
    (first:Rooted t sc u x V M m J) (d:ReadFrame J H) (old:Intact V M m V' M'):
    Rooted t sc u x V' M' (m+1) Y:=
  first.move ((d.archive sz).trans (out.archive sz)) old (Nat.le_succ m)

theorem Finished.prices (out:Finished H Y N x y k R L birth paid) (sz:Small b 66)
    (c:Continuation sc u x H.main N V M dec m arg):
    Continuation sc u x Y.main N V M dec m arg:=by
  have p:=out.rest 13 (sz.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g:=out.rest 28 (sz.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a:=c.photo
  exact ⟨c.read.transfer p,c.sender,fun i m=>(p _ _).trans (c.sig _ m),
    ⟨⟨fun i m=>(g _ _).trans (a.plus _ m),fun i m=>(g _ _).trans (a.idle _ m),
      fun i m=>(g _ _).trans (a.mark _ m),fun i m _ u v=>(g _ _).trans (a.prev i m _ u v)⟩,
      fun i m=>(g _ _).trans (a.present _ m)⟩⟩

theorem Continuation.toPool (c:Continuation sc u x Y.main N V M dec m arg)
    (now:Current Y.main N y) (live:Live Y.main N y.line.desk.s)
    (focus:Bias.Focused sc u y V M dec (m+1) m):
    Pool Y sc u x y V M dec (m+1) N m arg.full:=
  ⟨c.photo,now,live,c.sender,focus,c.sig,c.read.origin⟩

#print axioms previous
#print axioms Finished.root
#print axioms Finished.prices
#print axioms Continuation.toPool
end WordAudit.Schur
