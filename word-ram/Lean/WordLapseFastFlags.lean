import WordReleaseNative
import WordLapseReleasePackage
import WordLapseEarlyBill
namespace WordAudit.Schur
open WordAudit.Clock.Agenda.Send.High.Lapse (Episode PostFlags Enrolled earlyFee earlyAddress nativeFee postFlagsOfRun prefixCost fast)
open WordAudit.Clock.Agenda.Send.High (release)
open WordAudit.Clock.Agenda.Send.High (trade)
open WordRAM.FieldCPU.Gift.Restore (highRows highWidth)
open RollKernel (Recipe)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 12500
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



theorem fastToFlags (r:Realized sc u x k tx) (a:Aim H.main X₀ name nn)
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
    (slots:Continuation sc u x H.main nn V M dec m arg)

    (backed:WordAudit.Anchor.Stripe.Backed H.aux V M (m+1) R L K (grand u))
    (primary:∀i<m+1,get H.main .digit 0 i 0=M i)
    (roomAll:Small b (n+amt+price t W+hitPrice t W))
    (codeFit:afterFlags (scratchFirst front t++[signedRestore]) t≤n)
    (pre:Start (linked front back t signedRestore) u
      (pack ctrl U ((stagedAt (inside front)).length+24)) n)

    {rk:Nat} (recipe:Recipe .rect (2*rk) (4*rk+1))
    (ep:Episode sc u x y bill k tx δ ticket)
    (inv:WordOrbit.Invoice F P) (sameTick:inv.tick=tx)
    (tabEq:t=recipe.tab) (dimEq:D=StencilStartup.directory recipe.tab u.n)
    (widthEq:W=FiveBound.width u.n) (Rnum:R=highRows u) (Lnum:L=highWidth u)
    (en:Enabled t sc u x) (step:Debit ac de y ed bill) (ticks:bill.ticks=1) (paid:bill.releases=1)
    (tracked:Tracked u x de) (src:ac.step=some y)
    (sm:Small b (m+1)) (ord:(WordRAM.order R L).filterMap dec=(Ground u).reverse)
    (ok:∀c i,dec c=some i→i∈Ground u) (focus:Bias.Focused sc u y V M dec (m+1) m)
    (timed:x.pre.time sc=some (o x.pre-o y))
    (max:Small b (3*K)) (words:WordRAM.Room b 3 1 16 L)
    (routes:Dormant.Routes H.main x nn) (before:Chrono.Tint.Model H.main nn (X₀).desk)
    (baseHigh:D+nn*nn≤U.ix (Tab+1))
    (oldDir:Pane.Directory b n D nn U x.line name)
    (vault:FieldCPU.Seal.kept D nn u U) (atlas:WordAudit.Clock.Agenda.Shelf.Atlas σ D nn (grand u))
    (axesFit:∀i∈x.line.desk.shelf.axes,i<nn ∧ name i<nn)
    (axisLength:x.line.desk.shelf.axes.length≤nn) (arenaFit:Small b (D+64*nn))
    (seen:∀i,Small b i→(D+11*nn ≤ i∧i<D+16*nn∨D+63*nn ≤ i∧i<D+64*nn)→index σ i=U.ix i)
    (enroll:∀Z Y:File b, TripleTable Y V M (m+1) R L K →
      Certified Z Y nn x y k R L (plan r δ) ticket.result.spent →
      Pool Y sc u x y V M dec (m+1) nn m arg.full →
      Scratch.Saved Y.main x k P₀ (wayPoint r δ).2 (wayPoint r δ).1 →
      (∀i j,get Y.main .gram 13 i j=get H.main .gram 13 i j) →
      (∀i j,get Y.main .gram 28 i j=get H.main .gram 28 i j) →
      Enrolled recipe.tab u sc x y V M m K top Y)
    {zone:Nat→Prop} (flow:Native.Flow.Good b zone 0 (linked front back t signedRestore))
    (notOut:¬zone (WordRAM.idx b (afterFlags (scratchFirst front t++[signedRestore]) t)).val)
    (blank:σ.out=[]) (startPC:σ.pc.val=front.length) {s:Machine b f} (n₀ prior:Nat)
    (fastRun:Native.Run C (env C u weights) (linked front back t signedRestore) s
      (.step (atPC σ H front.length)) prior)
    (fastFee:prior≤2*(trade u+1)+fast u inv.tick.children.length)
    (startLower:n₀≤n) (startUpper:n≤n₀+2*(trade u+1)+fast u inv.tick.children.length):
    let whole:=linked front back t signedRestore
    let p:=afterFlags (scratchFirst front t++[signedRestore]) t
    ∃ (v:Ctrl F P) (Y:File b) (n' q:Nat),
      Native.Run C (env C u weights) whole s (.step (state C Y (pack v (tape v) p))) q ∧
      PostFlags recipe C whole u sc x y bill k tx δ ticket ep v (tape v) Y name S V M p n' top m K ∧
      n₀≤n' ∧ n'≤n₀+prefixCost recipe u x y k inv ∧ q≤prefixCost recipe u x y k inv := by
  intro whole p
  subst t D W R L
  have sameR:r=ep.real:=Subsingleton.elim _ _
  subst r
  obtain ⟨v,Z,Y,q,j,run,toll,jFit,st,fieldBuf,table,cert,pool,saveZ,saveY,aliases,
    gr13,gr28,ix,sz,sideZ⟩:=
    nativeRelease (front:=front) (back:=back) (weights:=weights) ep.real a low c dst last arch width sz room alive
      wired tabs ids answers old le pos high shown buf cap model size hp ceil sp live roster his ready dims side slots
      backed primary roomAll codeFit pre ep.event ep.old ep.book ep.line en step ticks paid tracked src
      sm ord ok focus timed max words routes before baseHigh
  let n' := n+j+price recipe.tab (FiveBound.width u.n)+hitPrice recipe.tab (FiveBound.width u.n)
  have lo : n≤n':=by unfold n';omega
  have wide : Small b n':=roomAll.down (by unfold n';omega)
  have full := enroll Z Y table cert pool saveY gr13 gr28
  have hz:get Y.main .gram 8 14 P₀=(if P₀∈(plan ep.real δ).desk.shelf.rows then 0 else 1):=
    (cert.aside _).trans sideZ
  have direct : Native.Run C (env C u weights) whole ⟨σ,H⟩ (.step (state C Y (jump v p))) q := by
    have eq:atPC σ H front.length=(⟨σ,H⟩:Machine b f):=
      congrArg (fun z=> (⟨z,H⟩:Machine b f)) (WordRAM.Native.Pane.Restart.asPC startPC)
    exact eq ▸ run
  have arrived := postFlagsOfRun (C:=C) (I:=env C u weights) recipe ep oldDir vault atlas
    axesFit axisLength low lo wide arenaFit seen ix st fieldBuf sz model full saveY aliases hz direct blank flow notOut
  have nativeTol:q≤nativeFee recipe u x y k inv:=by unfold nativeFee;rw [sameTick];exact toll
  have hzFee:=earlyFee recipe u x y k inv en.legal
  have addr:=earlyAddress (x:=x) (y:=y) recipe inv jFit
  refine ⟨v,Y,n',_,fastRun.append run,arrived,startLower.trans lo,?_,?_⟩
  · unfold prefixCost n'
    omega
  unfold prefixCost
  omega

#print axioms fastToFlags
end WordAudit.Schur
