import WordReleaseBath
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
open Chrono.Relay.Wing (Enrolled commitDone splitDone)
open Salary.Roster.Journal (Placed)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open ParityUnits
variable {Y J:File b} {birth:Birth F P} {paid:Bool}

open Chrono.Relay.Dye (Guard)
open Chrono.Tint.Photo (Taken)
open Bias.Pay (Current Pool)
open Bias.Pay.Cycle (ArchiveFrame Rooted)
open WordRAM.Native.Centers (Intact)
open PortController (grand)
open Ingest (bit dir)
local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log

structure Complete (H Y:File b) (N:Nat) (x y:Sheet F P) (k R L:Nat) (g:Birth F P) (paid:Bool):Prop where
  decor:Chrono.Relay.Grant.Decorated Y.main N y
  aside:∀j,14≤j→j≤17→j≠16→∀i,get Y.main .gram 8 j i=get H.main .gram 8 j i
  gate:Wired Y.main y.line.desk.s
  idle:∀i∈axes y,get Y.main .gram 8 16 i=bit (decide (role y i=.idle))
  const:Const Y.env
  len:atReg Y.env .terms N
  cell:atReg Y.env .ti (if paid then Chrono.slot x.book (some k) else 0 : Nat)
  bl:atReg Y.env .blocks R
  wi:atReg Y.env .width L
  digit:Y.main .digit=H.main .digit
  auxDigit:Y.aux .digit=H.aux .digit
  auxGram:Y.aux .gram=H.aux .gram
  rest:∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → ∀j k,get Y.main .gram p j k=get H.main .gram p j k


theorem Complete.archive (out:Complete H Y N x y k R L birth paid):ArchiveFrame H Y:=
  fun j _ i=>out.rest 13 (out.const.space.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) i j

theorem Complete.root (out:Complete H Y N x y k R L birth paid)
    (first:Rooted t sc u x V M m J) (d:ReadFrame J H) (old:Intact V M m V' M'):
    Rooted t sc u x V' M' (m+1) Y:=
  first.move ((d.archive out.const.space).trans out.archive) old (Nat.le_succ m)

theorem Complete.after (p:Guard H.main prior) (out:Resumed {H with main:=prior} Y N x y k R L birth paid)
    (w:Wired H.main birth.desk.s)
    (saved:∀i∈axes y,get prior .gram 8 16 i=bit (decide (role y i=.idle))):
    Complete H Y N x y k R L birth paid:=by
  have s:=out.const.space
  exact ⟨out.decor,fun j l m ne i=>(out.aside j l m i).trans (p.gr 8 (s.down (by decide))
      j (s.down (by omega)) (by omega) i),
    out.gate (Dormant.wire (birth:=birth) s p w),
    fun i mi=>(out.aside 16 (by decide) (by decide) i).trans (saved _ mi),
    out.const,out.len,out.cell,out.bl,out.wi,(out.digit.trans (p.other _ (by decide))),
    out.auxDigit,out.auxGram,fun i si a b c d e j l=>(out.rest i si a b c d e j l).trans
      (p.all si d j l)⟩

def painted (front:List Native.Code):List Native.Code:=front++[.execute false Dormant.paint]
def finishPoolCode (front back:List Native.Code) (t:Table):List Native.Code:=
  finishDoneCode (painted front) back t
def afterPool (front:List Native.Code) (t:Table):Nat:=rawExit (painted front) t+21+28
theorem afterPool_length (front:List Native.Code) (t:Table):
    (finishPoolCode front [] t).length=afterPool front t:=by
  rw [finishPoolCode,finishDoneCode,List.append_nil,List.length_append,splitDoneLength]
  rfl
theorem poolPlace (front back:List Native.Code) (t:Table):
    (finishPoolCode front back t).getD front.length (.ordinary .abort)=.execute false Dormant.paint:=by
  simp [finishPoolCode,finishDoneCode,splitDoneFront,beforeBranch,painted,List.append_assoc,
    List.getD]
local notation "whole" => finishPoolCode front back t
local notation "entryPC" => rawExit (painted front) t

/-- One fully charged deterministic release dispatch. Neither the two-way
choice nor the idle flags of the resulting agenda are given as input. -/
theorem finishPool (r:Realized sc u x k tx) (en:Enabled t sc u x)
    (step:Debit ac de y ed bill) (ticks:bill.ticks=1)
    (tr:Tracked u x de) (src:ac.step=some y)
    (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (book:y.book=ticket.result.book) (line:y.line=ticket.result.front)
    (model:WordField.Model X₀ name top S)
    (ins:Inputs (tape ctrl) X₀ x.book k name)
    (face:pick (ctrl.index 21) G₀ J₀=wayPoint r δ)
    (st:Began H.env nn P₀ (wayPoint r δ).2 a₀ R L) (lost:atReg H.env .old k)
    (live:∀i∈axes x.pre,i<nn) (slots:Continuation sc u x H.main nn V M dec m arg)
    (tabs:Nest.Tabs H.main nn x.book) (sm:Small b (m+1))
    (table:TripleTable H V M (m+1) R L K)
    (ord:(WordRAM.order R L).filterMap dec=(Ground u).reverse)
    (ok:∀ c n,dec c=some n → n∈Ground u)
    (focus:Bias.Focused sc u y V M dec (m+1) m)
    (timed:x.pre.time sc=some (o x.pre-o y))
    (max:Small b (3*K)) (room:Room b 3 1 16 L)
    (buffer:Buffer t S nn W D (tape ctrl)) (cap:nn≤64*W*W) (high:top≤nn)
    (sp:Small b (nn+2)) (roster:Placed H.main x)
    (base:Panel H.main nn u x.book (some k) (plan r δ))
    (side:get H.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1)
    (low:2≤nn) (axis:Nest.Axis H.main nn (Nest.shield x.book k x.book.cs))
    (gate₀:Wired H.main (plan r δ).desk.s)
    (hidden:Build.Hidden H.main nn (s₀).offset (grand u) k)
    (routes:Dormant.Routes H.main x nn)
    (pre:Start whole u (jump ctrl front.length) n)
    (fit:entryPC+21+28≤n) (space:Small b (n+hitPrice t W)):
    ∃(Y:File b) (u':Ctrl F P) (fee:Nat),Native.Run C (env C u weights) whole
      (state C H (jump ctrl front.length))
      (.step (state C Y (jump u' (entryPC+21+28)))) fee ∧
      fee≤hitPrice t W+1544+233*R+60*L+3003*nn+409*y.book.cs.length ∧
      Preserve (tape ctrl) (tape u') ∧ Buffer t S nn W D (tape u') ∧
      Start whole u (jump u' (entryPC+21+28)) (n+hitPrice t W) ∧
      TripleTable Y V M (m+1) R L K ∧
      Complete H Y nn x y k R L (plan r δ) ticket.result.spent ∧
      Pool Y sc u x y V M dec (m+1) nn m arg.full:=by

  have s:=st.space
  have d:=Dormant.data r en step ticks slots tabs axis hidden routes
  obtain ⟨o₀,q,e,le,p,fr,saved⟩:=Dormant.dyed r st lost low (sp.down (by omega)) d event old book line
    live (WordOrbit.Packed.high en.legal (en.move src).reached).2 base
  let Z:File b:={H with main:=o₀}
  have eq:(painted front).length=front.length+1:=by rw [painted,List.length_append];rfl
  have pc:(painted front).length≤n:=by unfold rawExit at fit;omega
  have run:Native.Run C (env C u weights) whole (state C H (jump ctrl front.length))
      (.step (state C Z (jump ctrl (painted front).length))) (q+1):=by
    rw [eq]
    exact .one (Salary.Gather.putMem (C:=C) (I:=env C u weights) (σ:=lower b C ctrl) (file:=H)
      (space.down (show front.length≤n+hitPrice t W by omega)) (poolPlace front back t) e)
  have pre':Start whole u (jump ctrl (painted front).length) n:=
    ⟨⟨pc,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  have kept:=Dormant.prices s p slots
  have side':get o₀ .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1:=
    (p.gr 8 (s.down (by decide)) 14 (s.down (by decide)) (by decide) _).trans side
  have bank:TripleTable Z V M (m+1) R L K:=by
    have z:StoredBank Z V M (m+1) R L K:=(StoredBank.ofTable table).move rfl (p.other _ (by decide))
    exact ⟨st.blocks,st.width,z.aux,z.main,z.norm,z.size⟩
  obtain ⟨Y,u',a,go,cost,safe,buf,done,tb,out⟩:=finishDone (C:=C) (weights:=weights) (H:=Z)
    (front:=painted front) (back:=back) r en step ticks tr src event old book line model ins face st lost live
    kept.read (moveTabs s tabs (fun _ sm ne=>p.all sm ne)) sm bank ord ok focus timed max room buffer
    cap high sp (Dormant.placed s p roster) fr side' pre' fit space
  have state₀:=Complete.after p out gate₀ saved
  exact ⟨_,_,_,run.append go,by omega,safe,buf,done,tb,state₀,out.toPool kept state₀.idle focus⟩

#print axioms Complete.root
#print axioms finishPool
end WordAudit.Schur
