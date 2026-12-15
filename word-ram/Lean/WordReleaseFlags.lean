import WordReleaseBridge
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


theorem Certified.rebase (a:Certified J Y N x y k R L birth paid) (gr:J.main .gram=H.main .gram)
    (dg:J.main .digit=H.main .digit) (ag:J.aux .gram=H.aux .gram) (ad:J.aux .digit=H.aux .digit):
    Certified H Y N x y k R L birth paid:=by
  refine ⟨a.decor,?_,a.roles,a.routes,a.gate,a.idle,a.const,a.len,a.cell,a.bl,a.wi,a.digit.trans dg,
    a.auxDigit.trans ad,a.auxGram.trans ag,?_⟩
  · intro i;rw [a.aside];unfold WordRAM.get;rw [gr]
  intro p sp b c d e f g i l
  rw [a.rest _ sp b c d e f g]
  unfold WordRAM.get;rw [gr]

theorem Certified.table (a:Certified H Y N x y k R L birth paid)
    (tb:TripleTable H V M m R L K):TripleTable Y V M m R L K:=by
  refine ⟨a.bl,a.wi,⟨?_,?_⟩,?_,tb.norm,tb.size⟩
  · intro t ht i hi j hj;unfold WordRAM.get;rw [a.auxDigit];exact tb.aux.digits _ ht _ hi _ hj
  · intro t ht i hi j hj;unfold WordRAM.get;rw [a.auxGram];exact tb.aux.matrix _ ht _ hi _ hj
  intro i hi;unfold WordRAM.get;rw [a.digit];exact tb.main _ hi

theorem finishFlagsPlace (front tail:List Native.Code) (t:Table):
    finishFlagsCode front tail t=latched front (commitFlags (rawExit front t+21)++tail) t (rawExit front t+21+16):=by
  simp only [finishFlagsCode,splitFlagsFront,latched,List.append_assoc]

local notation "whole" => finishFlagsCode front back t
local notation "entryPC" => rawExit front t

/-- The pre-release matrix and the signed price table determine both branches,
including the final per-axis role and per-slot route rows. -/
theorem finishFlags (r:Realized sc u x k tx) (en:Enabled t sc u x)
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
    (prior:Chrono.Tint.Model H.main nn (X₀).desk) (paidCount:bill.releases=1)
    (pre:Start whole u (jump ctrl front.length) n)
    (fit:afterFlags front t≤n) (space:Small b (n+hitPrice t W)):
    ∃(Y:File b) (u':Ctrl F P) (fee:Nat),Native.Run C (env C u weights) whole
      (state C H (jump ctrl front.length))
      (.step (state C Y (jump u' (afterFlags front t)))) fee ∧
      fee≤hitPrice t W+1544+233*R+60*L+23003*nn+409*y.book.cs.length ∧
      Preserve (tape ctrl) (tape u') ∧ Buffer t S nn W D (tape u') ∧
      Start whole u (jump u' (afterFlags front t)) (n+hitPrice t W) ∧
      TripleTable Y V M (m+1) R L K ∧
      Certified H Y nn x y k R L (plan r δ) ticket.result.spent ∧
      Pool Y sc u x y V M dec (m+1) nn m arg.full:=by
  have d:=Dormant.data r en step ticks slots tabs axis hidden routes
  rw [finishFlagsPlace] at pre
  unfold afterFlags at fit
  obtain ⟨J,u',a,run,cost,keep,buf,done,tb,hold,gr,dg,ag,ad⟩:=
    triggerAt (C:=C) (weights:=weights) r en step ticks rfl event old model ins face st lost
      live slots.read tabs sm table ord ok focus timed max room buffer cap high pre (by omega) space
  rw [←finishFlagsPlace] at run done
  obtain ⟨roster',base'⟩:=stampKept gr roster base
  have side':get J.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1:=by
    unfold WordRAM.get;rw [gr];exact side
  have d':Dormant.PaintData J.main u x k nn:=by
    have trans:∀p i j,get J.main .gram p i j=get H.main .gram p i j:=by
      intro p i j;unfold WordRAM.get;rw [gr]
    exact ⟨⟨(trans _ _ _).trans d.stash.off,(trans _ _ _).trans d.stash.size,(trans _ _ _).trans d.stash.rem⟩,
      fun i mi=>(trans _ _ _).trans (d.axis _ mi),fun i mi=>(trans _ _ _).trans (d.prior _ mi),
      fun i mi=>(trans _ _ _).trans (d.mask _ mi),fun j mj i mi=>(trans _ _ _).trans (d.book _ mj _ mi)⟩
  have prior':Chrono.Tint.Model J.main nn (X₀).desk:=Hue.upright prior (by
    intro j _ _ i;unfold WordRAM.get;rw [gr])
  have gate':Wired J.main (plan r δ).desk.s:=by
    intro i mi;unfold Chrono.Tint.Entry.view WordRAM.get;rw [gr];exact gate₀ i mi
  have full:Small b ((splitFlagsFront front t).length+37):=space.down (by rw [splitFlagsLength];omega)
  let τ:=lower b C (jump u' entryPC)
  obtain ⟨Y,c,route,le,stamp⟩:=Hue.bothAt (C:=C) (I:=env C u weights) (σ:=τ)
    (splitFlagsFront front t) back full r event old book line hold tb.br tb.bw low sp d' live
    base' prior' roster' gate' step tr en src paidCount side'
  rw [splitFlagsLength] at route
  have finish:Start whole u (jump u' (afterFlags front t)) (n+hitPrice t W):=
    ⟨⟨by change entryPC+21+38≤_;omega,done.moves.2⟩,done.prog,done.rows,done.pairs,done.columns⟩
  have cert:=stamp.rebase gr dg ag ad
  exact ⟨Y,u',_,run.append route,by omega,keep,buf,finish,cert.table table,cert,cert.toPool slots focus⟩

#print axioms finishFlags
end WordAudit.Schur
