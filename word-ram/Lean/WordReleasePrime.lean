import WordReleaseBrush
import WordReleaseCertified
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


namespace Hue
open Dormant
open WordOrbit.Stamp.Color (Tags read)
local notation "rosters" => Station.splitPool u x.book k x.routes
local notation "cover" => Nest.shield x.book k x.book.cs

open Chrono (readAt)
open Chrono.Tint.Station (access)
open Chrono.Tint (Model UpTo First Second)
open Chrono.Relay.Dye (Guard)
theorem page (f:UpTo h prior m) (sp:Small b p) (ne:p≠8) (i j:Nat):
    get prior .gram p i j=get h .gram p i j:=by
  have sm:Small b (WordRAM.idx b i).val:=(WordRAM.idx b i).isLt
  have t:=f.gr p sp _ sm j (.inl ne)
  have e:WordRAM.idx b (WordRAM.idx b i).val=WordRAM.idx b i:=Fin.ext (idx_eq sm)
  unfold WordRAM.get at t;rw [e] at t;exact t

theorem carry (s:Small b 66) (p:UpTo h prior m) (pkt:Packet h u x k N birth):
    Packet prior u x k N birth:=by
  have d:=pkt.paint
  have eq (j:Nat) (l:j≤66) (ne:j<15∨17<j):=fun i=>p.gr 8 (s.down (by decide)) _ (s.down l) i (by omega)
  have a:=eq 26 (by decide) (by decide)
  have pt:PaintData prior u x k N:=
    ⟨⟨(a _).trans d.stash.off,(a _).trans d.stash.size,(a _).trans d.stash.rem⟩,
      fun i mi=>(eq 22 (by decide) (by decide) _).trans (d.axis _ mi),
      fun i mi=>(page p (s.down (by decide)) (by decide) _ _).trans (d.prior _ mi),
      fun i mi=>(page p (s.down (by decide)) (by decide) _ _).trans (d.mask _ mi),
      fun j mj i mi=>(page p (s.down (by decide)) (by decide) _ _).trans (d.book _ mj _ mi)⟩
  have e:=page p (s.down (show 2≤66 by decide)) (by decide)
  have e':=page p (s.down (show 7≤66 by decide)) (by decide)
  have l:=pkt.panel.live
  have v:Live prior N birth.desk.s:=by
    refine ⟨fun i si=>by rw [eq 4 (by decide) (by decide)];exact l.toTable _ si,?_,l.room⟩
    intro i mi
    unfold Chrono.Relay.parent Chrono.Relay.key
    rw [eq 4 (by decide) (by decide)]
    exact l.valid i mi
  have tr:tracks prior 0 N (block birth):=fun i mi=>(eq 0 (by decide) (by decide) _).trans (pkt.tree.rows _ mi)
  have pan:=pkt.panel
  have table:Panel prior N u x.book (some k) birth:=
    ⟨tr,v,⟨fun i m=>(e _ _).trans (pan.idx.first _ m),fun i m=>(e _ _).trans (pan.idx.last _ m),
    fun j m i mi=>(e' _ _).trans (pan.idx.bits _ m _ mi)⟩,⟨fun i mi=>(e _ _).trans (pan.his.left _ mi),
    fun i mi=>(e _ _).trans (pan.his.right _ mi),pan.his.bound⟩,
    fun i mi=>(eq 3 (by decide) (by decide) _).trans (pan.present _ mi)⟩
  refine ⟨pt,table,?_,tr,?_⟩
  · intro i mi
    unfold Chrono.Tint.Entry.view
    rw [eq 19 (by decide) (by decide)]
    exact pkt.gate _ mi
  intro i mi on
  rw [eq 5 (by decide) (by decide),eq 6 (by decide) (by decide)]
  exact pkt.tree.read i mi on
#print axioms carry

open Chrono.Tint (Data Accept Supplied)
theorem upright (old:Model h N a)
    (f:∀j,15≤j→j≤17→∀i,get prior .gram 8 j i=get h .gram 8 j i):
    Model prior N a:=by
  obtain ⟨g,rows,correct⟩:=old
  refine ⟨g,fun i hi=>?_,correct⟩
  unfold Accept
  rw [f 15 (by decide) (by decide),f 16 (by decide) (by decide),f 17 (by decide) (by decide)]
  exact rows _ hi

theorem supply (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (st:Began ρ N P₀ (wayPoint r δ).2 a₀ R L) (lost:atReg ρ .old k)
    (live:∀i∈axes x.pre,i<N)
    (pkt:Packet h u x k N (plan r δ)) (sp:Small b (N+1))
    (claim:Scatter.goal u x k (s₀).offset (Scatter.remain u x k)=number (plan r δ).desk)
    (prior:Model A N (X₀).desk) (baseline:∀j,j=15∨j=17→∀i,get h .gram 8 j i=get A .gram 8 j i):
    Supplied (form paid) h ρ N (tags (plan r δ) paid):=by
  intro i mi z up
  let γ:=bind ρ .inner i
  let f:=tags (plan r δ) paid i
  have c:Began γ N P₀ (wayPoint r δ).2 a₀ R L:=
    ⟨⟨st.one,st.neg,st.space⟩,st.width,st.left,st.right,st.stem,st.tip,st.blocks,st.terms⟩
  have s:=st.space
  have si:atReg γ .inner i:=one_bound (st.terms.small.down (Nat.le_of_lt mi))
  have first:UpTo h (First z i f) (i+1):=(up.incl (Nat.le_succ i)).put (by decide) (by decide) _
  have second:UpTo h (Second z i f) (i+1):=first.put (by decide) (by decide) _
  obtain ⟨labels,store,correct⟩:=prior
  have data (m:i∈(X₀).desk.shelf.axes):Accept A i (read (X₀).desk.s i):=by
    rw [←correct i m];exact store _ mi
  have a:priorSide z x i true:=by
    intro on
    exact (up.gr 8 (s.down (by decide)) 15 (s.down (by decide)) _
      (.inr (.inr (.inr ⟨Nat.le_refl _,si.small⟩)))).trans ((baseline 15 (by decide) _).trans (data on).1)
  have b₁:priorSide (First z i f) x i false:=by
    intro on
    have fr:Chrono.Frame z (First z i f) 8 15:=Chrono.Frame.id.put _ _
    exact (fr.gr 8 (s.down (by decide)) 17 (s.down (by decide)) (by decide) _).trans
      ((up.gr 8 (s.down (by decide)) 17 (s.down (by decide)) _
        (.inr (.inr (.inr ⟨Nat.le_refl _,si.small⟩)))).trans ((baseline 17 (by decide) _).trans (data on).2.1))
  refine ⟨side r event old c lost live si mi (carry s up pkt) sp true claim a,
    side r event old c lost live si mi (carry s first pkt) sp false claim b₁,?_⟩
  have last:=carry s second pkt
  rw [idleMatch r event old]
  exact color r c.toConst c.terms sp lost si mi last.paint last.tree event old claim

#print axioms supply
open Alarm.TriggerBit (keepAt replayAt replay)
open Chrono.Tint (Data Accept Supplied)
structure PrimedPaint (H Y:File b) (u:Input F P) (x y:Sheet F P) (k N R L j:Nat) (g:Birth F P):Prop where
  beg:Began Y.env N g.root j g.tip R L
  lost:atReg Y.env .old k
  panel:Panel Y.main N u x.book (some k) g
  roster:Placed Y.main x
  gate:Wired Y.main g.desk.s
  roles:Model Y.main N y.line.desk
  routes:Chrono.Record.Data Y.main N x
  side:∀i,get Y.main .gram 8 14 i=get H.main .gram 8 14 i
  aux:Y.aux=H.aux
  other:∀a,a≠.gram → Y.main a=H.main a
  rest:∀p,Small b p→p≠8→∀i j,get Y.main .gram p i j=get H.main .gram p i j

theorem prepare (r:Realized sc u x k tx)
    (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (book:y.book=ticket.result.book) (line:y.line=ticket.result.front)
    (st:Began H.env N P₀ (wayPoint r δ).2 a₀ R L) (lost:atReg H.env .old k)
    (low:2≤N) (sp:Small b (N+1)) (d:PaintData H.main u x k N)
    (live:∀i∈axes x.pre,i<N)
    (base:Panel H.main N u x.book (some k) (plan r δ))
    (prior:Model H.main N (X₀).desk) (roster:Placed H.main x)
    (gate₀:Wired H.main (plan r δ).desk.s):
    ∃o q,Exec H.main H.env (colorCmd ticket.result.spent) o q ∧ q+1≤19000*N ∧
      PrimedPaint H {H with main:=o} u x y k N R L (wayPoint r δ).2 (plan r δ):=by
  obtain ⟨_,_,claim,U₀,valid,tree⟩:=planned r event old live book
  obtain ⟨z,e,m,forest,v⟩:=Chrono.Relay.Dye.forest st.toConst sp st.terms st.left st.right valid tree base.rows base.live
  have s:=st.space
  have pkt:Packet z u x k N (plan r δ):=⟨lifted s m d,panel s m base forest.rows v,
    wire (birth:=plan r δ) s m gate₀,forest⟩
  have go:=supply (paid:=ticket.result.spent) r event old st lost live pkt sp claim prior
    (fun j l=>m.gr 8 (s.down (by decide)) _ (s.down (by omega)) (by omega))
  obtain ⟨o,⟨q,run,cost⟩,p,done⟩:=Chrono.Tint.change st.toConst st.terms go
  have limit:=Nat.mul_le_mul_left N (budget ticket.result.spent)
  have complete:Model o N y.line.desk:=⟨_,done,fun i mi=>tagsMatch r event old line (planFold r U₀ valid tree) mi⟩
  have fr:=carry s p pkt
  have stay:∀p,Small b p→p≠8→∀i j,get o .gram p i j=get H.main .gram p i j:=
    fun _ sm ne i j=>(page p sm ne i j).trans (m.all sm ne i j)
  have a:Placed o x:=by
    have e:=stay 14 (s.down (by decide)) (by decide)
    exact ⟨fun i mi=>(e _ _).trans (roster.left _ mi),fun i mi=>(e _ _).trans (roster.right _ mi),
      fun i mi=>(e _ _).trans (roster.keys _ mi),(stay 5 (s.down (by decide)) (by decide) _ _).trans roster.count⟩
  refine ⟨o,_,.both e run,by omega,st,lost,fr.panel,a,fr.gate,complete,fr.paint.book,?_,rfl,
    fun a ne=>(p.other _ ne).trans (m.other _ ne),stay⟩
  exact fun i=>(p.gr 8 (s.down (by decide)) 14 (s.down (by decide)) i (.inr (.inl (by decide)))).trans
    (m.gr 8 (s.down (by decide)) 14 (s.down (by decide)) (by decide) i)

#print axioms prepare
theorem tintedAt (front back:List Native.Code) (room:Small b (front.length+4))
    (r:Realized sc u x k tx)
    (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (book:y.book=ticket.result.book) (line:y.line=ticket.result.front)
    (held:Holds H.env N P₀ (wayPoint r δ).2 a₀ k) (br:atReg H.env .blocks R) (bw:atReg H.env .width L)
    (low:2≤N) (sp:Small b (N+1)) (d:PaintData H.main u x k N)
    (live:∀i∈axes x.pre,i<N)
    (base:Panel H.main N u x.book (some k) (plan r δ))
    (prior:Model H.main N (X₀).desk) (roster:Placed H.main x)
    (gate₀:Wired H.main (plan r δ).desk.s):
    ∃Y q,Native.Run C I (front++tinted ticket.result.spent++back)
      (atPC σ H front.length) (.step (atPC σ Y (front.length+5))) q ∧ q≤19000*N+12 ∧
      PrimedPaint H Y u x y k N R L (wayPoint r δ).2 (plan r δ):=by
  let body:List Native.Code:=[.execute false (colorCmd ticket.result.spent)]
  obtain ⟨B,a,h,w,beg,cut⟩:=replayAt (C:=C) (I:=I) (σ:=σ) front (body++back) (room.down (by omega)) held br bw
  obtain ⟨o,q,e,c,p⟩:=prepare r event old book line beg cut low sp (by rw [h];exact d) live
    (by rw [h];exact base) (by rw [h];exact prior) (by rw [h];exact roster) (by rw [h];exact gate₀)
  let Y:File b:={B with main:=o}
  have place:(front++tinted ticket.result.spent++back).getD (front.length+4) (.ordinary .abort)=
      .execute false (colorCmd ticket.result.spent):=WordBootCell.embedded front (tinted ticket.result.spent) back 4 (by change 4<5;decide)
  have go:Native.Run C I (front++tinted ticket.result.spent++back)
      (atPC σ B (front.length+4)) (.step (atPC σ Y (front.length+5))) (q+1):=
    .one (Salary.Gather.putMem room place e)
  have before:Native.Run C I (front++tinted ticket.result.spent++back)
      (atPC σ H front.length) (.step (atPC σ B (front.length+4))) 12:=by
    simpa only [tinted,body,List.append_assoc] using a
  refine ⟨_,_,before.append go,by omega,p.beg,p.lost,p.panel,p.roster,p.gate,p.roles,p.routes,?_,
    p.aux.trans w,?_,?_⟩
  · rw [←h];exact p.side
  · rw [←h];exact p.other
  rw [←h];exact p.rest

#print axioms tintedAt
end Hue
end WordAudit.Schur
