import WordReleaseOpen
import WordReleaseFinal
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
local notation "Gx" => firstGate front t
local notation "GS" => firstGate front t++back
variable {i:Nat}

def releaseCode (front back:List Native.Code) (t:TensorBlocks.Table):List Native.Code:=
  finishCode (firstGate front t) back t
def releasePC (front:List Native.Code) (t:TensorBlocks.Table):Nat:=
  rawExit (firstGate front t) t+21+27

def releaseTail (front back:List Native.Code) (t:TensorBlocks.Table):List Native.Code:=
  let f:=firstGate front t
  let pc:=rawExit f t
  ChartNative.body (hitSense t) f.length++[.ordinary (.jump pc)]++
    branch (pc+21+7)++Chrono.Relay.Wing.commit (pc+21)++back

theorem releasePlace (front back:List Native.Code) (t:TensorBlocks.Table):
    releaseCode front back t=firstGate front t++releaseTail front back t:=by
  simp only [releaseCode,finishCode,splitFront,beforeBranch,releaseTail,List.append_assoc]

theorem releaseLength (front back:List Native.Code) (t:TensorBlocks.Table):
    (releaseCode front back t).length=releasePC front t+back.length:=by
  simp only [releaseCode,finishCode,List.length_append,splitLength,Chrono.Relay.Wing.commitLength,releasePC]

theorem Finished.extend (z:Finished J Y N x y k R L birth paid)
    (aux:J.aux=H.aux) (digit:J.main .digit=H.main .digit)
    (rows:∀p,Small b p→p≠8→∀j l,get J.main .gram p j l=get H.main .gram p j l):
    Finished H Y N x y k R L birth paid:=by
  exact ⟨z.roster,z.idx,z.present,z.prior,z.history,z.cell,z.bl,z.wi,z.digit.trans digit,
    z.auxDigit.trans (congrFun aux _),z.auxGram.trans (congrFun aux _),
    fun p sm a b c d e j l=>(z.rest p sm a b c d e j l).trans (rows p sm d j l)⟩

def releaseFee (t:TensorBlocks.Table) (u:Input F P) (x:Sheet F P) (k W c R L:Nat):Nat:=
  openingCost t u x k W c+hitPrice t W+1375+233*R+60*L+774*PortBill.physical u.n

local notation "program₀" => releaseCode front back t
local notation "PC₀" => releasePC front t

/-- Both release variants are one fixed piece of code. The existential ticket
is an output specification, never a register, ROM word, or branch parameter. -/
theorem actualAt (r:Realized sc u x k tx) (a:Aim H.main X₀ name nn)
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
    (bank:StoredBank H V M (m+1) R L K) (slots:Priced sc u x H.main V M dec m arg)
    (en:Enabled t sc u x) (step:Debit ac de y ed bill) (ticks:bill.ticks=1)
    (tr:Tracked u x de) (src:ac.step=some y)
    (issue:Issued u x bill de ed tx) (key:tx.key=some (k,δ))
    (sm:Small b (m+1)) (ord:(WordRAM.order R L).filterMap dec=(Ground u).reverse)
    (ok:∀ c n,dec c=some n → n∈Ground u)
    (focus:Bias.Focused sc u y V M dec (m+1) m)
    (timed:x.pre.time sc=some (o x.pre-o y))
    (max:Small b (3*K)) (limit:Room b 3 1 16 L)
    (space:Small b (n+amt+price t W+hitPrice t W)) (fit:PC₀≤n)
    (pre:Start program₀ u (pack ctrl U ((stagedAt (inside front)).length+24)) n):
    ∃ (v:Ctrl F P) (Y:File b) (q₀ j:Nat) (q:Pocket F P),
      Native.Run C (env C u weights) program₀ (atPC σ H front.length)
        (.step (state C Y (jump v PC₀))) q₀ ∧
      q₀≤releaseFee t u x k W tx.children.length R L ∧ j≤amt ∧
      Start program₀ u (jump v PC₀) (n+j+price t W+hitPrice t W) ∧ Buffer t S nn W D (tape v) ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→v.index i=index σ i) ∧
      (∀i,3≤i→i<v.index 2→v.field i=U.mem i) ∧
      TripleTable Y V M (m+1) R L K ∧
      Priced sc u x Y.main V M dec m arg ∧
      Finished H Y nn x y k R L (plan r δ) q.result.spent ∧
      RoundState.Trigger r.pre.state δ ∧
      RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k q ∧
      y.line=q.result.front ∧ y.book=q.result.book:=by
  obtain ⟨event,ticket,open₀,line,book⟩:=authentic r en step ticks issue key src
  have edge:(Gx).length≤n:=by unfold releasePC rawExit at fit;omega
  rw [releasePlace] at pre
  obtain ⟨u',J,q₀,j,run,cost,jm,done,buf',r₁,r₂,ins,face,s,panel,st,lost,aux,side',
    digit,rows,table,slots',tabs'⟩:=openAt (front:=front) (back:=releaseTail front back t)
    (weights:=weights) r a low c dst last arch width sz room alive wired tabs ids answers old
    le pos high shown buf cap model size hp ceil sp live roster his ready dims side bank slots
    (space.down (by omega)) edge pre event open₀ book
  rw [←releasePlace] at done run
  have step₀:Start (finishCode Gx back t) u (jump u' (Gx).length) (n+j+price t W):=done
  have width₀:rawExit Gx t+21+27≤n+j+price t W:=by unfold releasePC at fit;omega
  obtain ⟨Y,v,q₁,route,le₁,keep,final,start,tb,out⟩:=finishAt (C:=C) (weights:=weights) r en step ticks
    tr src event open₀ book model ins face st lost live slots' tabs' sm table ord ok focus timed max limit
    buf' cap ceil sp s panel side' step₀ width₀ (space.down (by omega))
  have cpu:Finished H Y nn x y k R L (plan r δ) ticket.result.spent:=out.extend aux digit rows
  have ext:Priced sc u x Y.main V M dec m arg:=slots.transfer
    (cpu.rest 13 (c.space.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨v,Y,_,j,ticket,run.append route,by unfold releaseFee;omega,jm,start,final,?_,?_,
    tb,ext,cpu,event,open₀,line,book⟩
  · intro i si before after
    exact (keep.fixed i (.inr (.inr (Nat.le_trans (StencilPort.headroom t).1 before)))).trans
      (r₁ i si before after)
  intro i lo hi
  have eq:v.index 2=u'.index 2:=keep.fixed 2 (.inl (by decide))
  rw [eq] at hi
  exact (keep.mem i lo hi).trans (r₂ i lo hi)

#print axioms actualAt
end WordAudit.Schur
