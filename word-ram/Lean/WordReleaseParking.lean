import WordReleaseArchive
import WordReleaseOpenReady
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

open ParityUnits (Units)
open ParitySenderTrack
open Chrono (block)
open Chrono.Double (Valid)
variable {a:Desk F P} {U₀:Units a.s.g Nat} {l₀:List Nat}

open Chrono (touched)
open Ingest (bit dir)



def scratchFirst (front:List Native.Code) (t:Table):List Native.Code:=
  receiving front t++Scratch.keepData++enter

theorem scratchLength (front:List Native.Code) (t:Table):
    (scratchFirst front t).length=(receiving front t).length+19:=by
  unfold scratchFirst;rw [List.length_append,List.length_append];rfl

local notation "Gx" => scratchFirst front t
local notation "GS" => scratchFirst front t++back

theorem openScratch (r:Realized sc u x k tx) (a:Aim H.main X₀ name nn)
    (low:2≤nn) (c:Arms H.env nn k (grand u)) (dst:index σ 26=idx) (last:index σ 19=nn)
    (arch:Anchor.Witness sc u x k H.aux name)
    (width:2*grand u≤nn) (sz:Small b ((s₀).offset+grand u))
    (room:∀j∈tx.children,Small b ((s₀).offset+(grand u+j)+1))
    (alive:Live H.main nn (X₀).desk.s)
    (wired:Wired H.main (X₀).desk.s) (tabs:Nest.Tabs H.main nn x.book)
    (ids:∀j∈x.book.cs,j<nn)
    (answers:∀j∈tx.children,get H.main .gram 8 22 j=Nest.encode (response u x j k tx name))
    (old:tracks H.main 0 nn (number (X₀).desk))
    (le:Tab≤D) (pos:idx=D+60*nn) (high:idx+2*nn≤U.ix (Tab+1))
    (shown:Shown C ctrl t nn D U σ n) (buf:Buffer t S nn W D U)
    (cap:nn≤64*W*W) (model:WordField.Model X₀ name top S)
    (size:(X₀).desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nn)
    (sp:Small b (nn+2)) (live:∀i∈axes x.pre,i<nn)
    (roster:Placed H.main x) (his:History H.main x.book nn) (ready:Chrono.Present H.main nn (axes x.pre))
    (dims:SavedDims H.main R L i)
    (side:get H.main .gram 8 14 P₀=if P₀∈(X₀).desk.shelf.rows then 0 else 1)
    (slots:Priced sc u x H.main V M dec m arg)
    (space:Small b (n+amt+price t W)) (fit:(Gx).length≤n)
    (pre:Start (GS) u (pack ctrl U ((stagedAt (inside front)).length+24)) n)
    (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket) (book:y.book=ticket.result.book):
    ∃ (v:Ctrl F P) (Y:File b) (q₀ j:Nat),
      Native.Run C (env C u weights) (GS) (atPC σ H front.length)
        (.step (state C Y (jump v (Gx).length))) q₀ ∧
      q₀≤openingCost t u x k W tx.children.length+2010+400*nn ∧ j≤amt ∧
      Start (GS) u (jump v (Gx).length) (n+j+price t W) ∧ Buffer t S nn W D (tape v) ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→v.index i=index σ i) ∧
      (∀i,3≤i→i<v.index 2→v.field i=U.mem i) ∧ Inputs (tape v) X₀ x.book k name ∧
      pick (v.index 21) G₀ J₀=wayPoint r δ ∧
      Placed Y.main x ∧ Panel Y.main nn u x.book (some k) (plan r δ) ∧
      Began Y.env nn P₀ (wayPoint r δ).2 a₀ R L ∧ atReg Y.env .old k ∧
      Y.aux=H.aux ∧
      (get Y.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1) ∧
      Y.main .digit=H.main .digit ∧
      (∀p,Small b p→p≠8→p≠27→∀j l,get Y.main .gram p j l=get H.main .gram p j l) ∧
      Priced sc u x Y.main V M dec m arg ∧
      Nest.Tabs Y.main nn x.book ∧ Nest.Axis Y.main nn (Nest.shield x.book k x.book.cs) ∧
      Wired Y.main (plan r δ).desk.s ∧ Build.Hidden Y.main nn (s₀).offset (grand u) k ∧
      Scratch.Saved Y.main x k P₀ (wayPoint r δ).2 (wayPoint r δ).1 ∧ Scratch.Alias Y.main X₀ name ∧
      ∀j,14≤j→j≤17→∀i,get Y.main .gram 8 j i=get H.main .gram 8 j i:=by
  have pc:(receiving front t).length+19≤n:=by rw [←scratchLength];exact fit
  have edge:endAt (stagedAt (inside front)) t≤n:=by rw [←receivedLength];omega
  have all:(GS)=receiver (stagedAt (inside front)) (Scratch.keepData++(enter++back)) t:=by
    unfold scratchFirst;rw [List.append_assoc,List.append_assoc,receivedPlace]
  rw [all] at pre
  obtain ⟨_,v,J,c₀,j,run,cost,jm,done,buf',r₁,r₂,args,aux,inputs,pick₀,post,priorWire,M₀,M₁,M₂,
    alt,keep,pkt,f,stash,res,cur,delta⟩:=writtenLiveFlag (front:=front) (back:=Scratch.keepData++(enter++back))
    (weights:=weights) r a low c dst last arch width sz room alive wired tabs ids answers old le pos high
    shown buf cap model size hp ceil space edge pre rfl event open₀
  rw [←all,←receivedLength] at run done
  have newSide:get H.main .gram 8 14 (plan r δ).root=
      if (plan r δ).root∈(plan r δ).desk.shelf.rows then 0 else 1:=by
    change get H.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1
    simpa only [priorSide r event open₀] using side
  obtain ⟨pay,dim,hidden,oth,save⟩:=provision c.space roster his ready dims newSide post
    alt keep pkt f stash res cur delta
  have shade:Nest.Axis J.main nn (Nest.shield x.book k x.book.cs):=by
    intro l m
    have u:=c.space.down (show 8≤66 by decide)
    have z:=c.space.down (show 22≤66 by decide)
    rw [delta.gr 8 u 22 z (by decide),res.cells 8 u 22 z (by decide),f.block 8 u 22 z (by decide)]
    exact pkt.flags _ m
  have dig:=oth _ (by decide:WordRAM.Bank.digit≠.gram)
  let τ:=lower b C (jump v (receiving front t).length)

  have keepAxis (t:Nat) (lo:12≤t) (hi:t≤17) (i:Nat):
      get J.main .gram 8 t i=get H.main .gram 8 t i:=by
    have u:=c.space.down (show 8≤66 by decide)
    have z:=c.space.down (show t≤66 by omega)
    rw [delta.gr 8 u t z (by omega),res.cells 8 u t z (by omega),f.block 8 u t z (by omega)]
    exact keep 8 u t z (by omega) i
  have decoder:Aim J.main X₀ name nn:=by
    refine ⟨a.low,a.lit,a.live,a.dest,?_⟩
    intro i mi
    exact ⟨(keepAxis 12 (by decide) (by decide) _).trans (a.decode _ mi).inv,
      (keepAxis 13 (by decide) (by decide) _).trans (a.decode _ mi).fwd,
      (keepAxis 14 (by decide) (by decide) _).trans (a.decode _ mi).row⟩
  obtain ⟨out,q₂,steps,le₂,e₀,s₁,s₂,pay₂,hidden₂,dim₂,priorWire₂,shade₂⟩:=
    Scratch.atStep (C:=C) (I:=env C u weights) (σ:=τ) (receiving front t) (enter++back)
      (space.down (by omega)) args pay r.sites.mem sp hidden live decoder dim priorWire shade
  rw [←List.append_assoc] at steps
  have pos₁:(receiving front t++Scratch.keepData).length=(receiving front t).length+1:=by
    rw [List.length_append];rfl
  have pos₂:(Gx).length=(receiving front t++Scratch.keepData).length+18:=by
    unfold scratchFirst;rw [List.length_append];rfl
  rw [←pos₁] at steps
  obtain ⟨Y,cost₁,path,lim,placed,panel,beg,lost,aux₁,side₁,digit,rows,pr,unsigned,shield,wire,hid,extra⟩:=
    raisedReadyFlags (C:=C) (I:=env C u weights) (σ:=τ) (H:={J with main:=out})
      (receiving front t++Scratch.keepData) back (space.down (by omega))
      r event open₀ book shade₂ priorWire₂ pay₂ args dim₂ hidden₂ live sp sz room
      ((slots.transfer (save 13 (c.space.down (by decide)) (by decide))).transfer (e₀.gr 13 (c.space.down (by decide)) (by decide)))
  rw [←pos₂] at path
  have start:Start (GS) u (jump v (Gx).length) (n+j+price t W):=
    ⟨⟨by change (Gx).length≤_;omega,done.moves.2⟩,done.prog,done.rows,done.pairs,done.columns⟩
  have bank:=rows 27 (c.space.down (by decide)) (by decide)
  refine ⟨v,Y,_,j,run.append (steps.append path),by unfold openingCost;omega,jm,start,buf',r₁,r₂,inputs,
    pick₀,placed,panel,beg,lost,aux₁.trans aux,side₁,digit.trans (e₀.dg.trans dig),
    fun p sm ne fix a i=>(rows p sm ne a i).trans ((e₀.gr p sm fix a i).trans (save p sm ne a i)),
    pr,unsigned,shield,wire,hid,s₁.move (bank 31),s₂.move bank,?_⟩
  intro t lt gt i
  exact (extra t lt gt i).trans ((e₀.gr 8 (c.space.down (by decide)) (by decide) t i).trans
    (keepAxis t (by omega) gt i))
#print axioms openScratch
end WordAudit.Schur
