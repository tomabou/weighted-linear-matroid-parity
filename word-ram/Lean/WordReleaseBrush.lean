import WordReleaseTubes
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
local notation "cut" => (plan r δ)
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
open WordOrbit.Stamp.Color (foldOld bornTip bornBud visible localAt)
def shownBit (g:Birth F P) (i:Nat):Bool:=g.desk.s.candidate i && !decide (i=g.desk.s.mouth g.fork)
def tags (g:Birth F P) (paid:Bool) (i:Nat):Tags:=
  if i∈g.desk.shelf.axes then
    if paid && touched g i then ⟨shownBit g i,false,shownBit g i⟩ else read g.desk.s i
  else ⟨false,false,paid && decide (i=g.bud)⟩

theorem tagsMatch (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (line:y.line=ticket.result.front) (fd:FoldData (plan r δ) N j)
    (m:i∈axes y):tags (plan r δ) ticket.result.spent i=read y.line.desk.s i:=by
  let g:=plan r δ
  have desk:=resultDesk r old line
  have perm:=(oldIdle r event old).1
  have fresh:g.desk.shelf.Fresh (g.desk.tag g.fork g.tip g.bud):=by
    have small:∀i∈g.desk.shelf.axes,i<g.tip:=fun i mi=>Desk.spareGt (Scatter.away r (perm.mem_iff.mp mi)).1
    exact ⟨fun m=>Nat.lt_irrefl _ (small _ m),fun m=>Nat.not_lt_of_ge (Nat.le_succ _) (small _ m),
      Nat.ne_of_lt (Nat.lt_succ_self _)⟩
  have stem:g.desk.s.before g.fork=some g.root:=fd.stem
  change i∈y.line.desk.shelf.axes at m
  rw [desk] at m ⊢
  cases h:ticket.result.spent
  · rw [h] at m
    change i∈g.desk.shelf.axes at m
    change tags g false i=read g.desk.s i
    simp only [tags,ite_eq_left m,Bool.false_and,Bool.false_eq_true,ite_false]
  rw [h] at m
  change i∈(g.desk.clip g.fork g.tip g.bud).shelf.axes at m
  change tags g true i=read (g.desk.clip g.fork g.tip g.bud).s i
  rcases (Shelf.axisRead.mp m).imp_right And.right with on|ht|hb
  · rw [foldOld fresh on]
    have off:i≠g.bud:=fun e=>fresh.2.1 (e ▸ on)
    have same:touched g i=true ↔ g.desk.s.activeKey g.fork (g.desk.s.g.block i):=by
      simp only [Chrono.touched,on,true_and,decide_eq_true_eq];rfl
    rw [tags,ite_eq_left on,Bool.true_and]
    simp only [same]
    split
    · simp [localAt,WordOrbit.Stamp.Color.visible,off,stem,shownBit,WordOrbit.Stamp.Color.read]
    rfl
  · change i=g.tip at ht
    subst i
    obtain ⟨opened,_⟩:=old.openedFork event (show (s₀).desk=(X₀).desk by rfl)
    have off:g.desk.s.candidate g.tip=false:=Bool.eq_false_iff.mpr (fun v=>fresh.1 (opened.bound _ v))
    have ne:g.tip≠g.bud:=fresh.2.2
    have drop:g.tip∉g.desk.shelf.axes:=fresh.1
    rw [bornTip fresh off]
    simp [tags,drop,ne,localAt]
  change i=g.bud at hb
  subst i
  have drop:g.bud∉g.desk.shelf.axes:=fresh.2.1
  change _=read (g.desk.s.fold g.fork g.tip g.bud) g.bud
  rw [bornBud,stem]
  simp [tags,drop,localAt]

theorem idleMatch (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket):
    bit (tags (plan r δ) paid i).idle=hue (plan r δ) i:=by
  unfold tags hue
  split
  next on=>
    simp only [on,true_and]
    split
    next touched₀=>
      have ne:(plan r δ).desk.s.g.role i≠.idle:=by
        intro e
        have q:=((oldIdle r event old).2 _ on).mp e
        rw [q.1,Bool.and_false] at touched₀
        contradiction
      simp [ne]
    rfl
  next off=>simp [off]

#print axioms tagsMatch
#print axioms idleMatch

def swatch (t:Tags) (plus:Bool):Bool:=if plus then t.plus else t.candidate
def priorSide (h:Mem b) (x:Sheet F P) (i:Nat) (plus:Bool):Prop:=
  i∈x.pre.line.desk.shelf.axes →
    get h .gram 8 (if plus then 15 else 17) i=bit (swatch (read x.pre.line.desk.s i) plus)

theorem side (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (st:Began ρ N P₀ (wayPoint r δ).2 a₀ R L) (lost:atReg ρ .old k)
    (live:∀i∈axes x.pre,i<N) (si:atReg ρ .inner i) (mi:i<N)
    (pkt:Packet h u x k N (plan r δ)) (sp:Small b (N+1)) (plus:Bool)
    (claim:Scatter.goal u x k (s₀).offset (Scatter.remain u x k)=number (plan r δ).desk)
    (prior:priorSide h x i plus):
    Reads h ρ (sideE paid plus) (bit (swatch (tags (plan r δ) paid i) plus)):=by
  have c:=st.toConst
  have row:Reads h ρ (readAt 0) (block (plan r δ) i):=by
    rw [←pkt.tree.rows _ mi];exact Chrono.Tint.read8 c si (by decide)
  by_cases on:i∈(plan r δ).desk.shelf.axes
  · rw [Chrono.block,ite_eq_left on] at row
    rw [tags,ite_eq_left on]
    unfold sideE
    apply row.no (by omega)
    have test:Reads h ρ Chrono.Double.test (bit (touched (plan r δ) i)):=.raw
      (Chrono.Double.compare c pkt.tree mi si) (by decide)
    have m:=(oldIdle r event old).1.mem_iff.mp on
    apply test.ite
    · intro hit
      have h₀:=hot r event old hit
      have base:Reads h ρ siteE (bit ((plan r δ).desk.s.candidate i)):=by
        have goal:get h .gram 8 0 i=Scatter.goal u x k (s₀).offset (Scatter.remain u x k) i:=by
          rw [claim];exact pkt.tree.rows i mi
        simpa using site r c st.terms sp si mi pkt.paint m h₀.inside goal h₀.site
      obtain ⟨same,diff,gate⟩:=reads r event old st live si mi pkt hit
      rw [hit,Bool.and_true]
      cases paid
      · cases plus
        · exact base
        have law:decide ((plan r δ).desk.s.g.role i=.plus)=
            ((plan r δ).desk.s.candidate i &&
              (!decide (i=door (plan r δ) i) && !(cover i && cover (door (plan r δ) i)))):=by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
            h₀.send,h₀.site,ne_eq]
        change Reads h ρ wakingE (bit (decide ((plan r δ).desk.s.g.role i=.plus)))
        rw [law];exact base.conj ((Reads.neg c same).conj diff)
      cases plus <;> exact base.conj (Reads.neg c gate)
    intro no
    have mask:Reads h ρ memberE (bit (x.book.sets k i)):=by
      rw [←pkt.paint.mask _ mi]
      exact .raw (.load (c.literal _ (by decide)) (var_read lost)
        (Ingest.Const.incAt c _ si (st.terms.small.down mi))) (by decide)
    obtain ⟨rank,ca⟩:=cold r event old on no
    simp only [no,Bool.and_false,Bool.false_eq_true,ite_false]
    apply mask.ite
    · intro a
      have ne:(plan r δ).desk.s.g.role i≠.plus:=fun v=>Bool.false_ne_true ((rank.mp v).1.symm.trans a)
      rw [ite_eq_left a] at ca
      cases plus <;> simp only [swatch,WordOrbit.Stamp.Color.read,ca,ne,decide_false,Bool.false_eq_true,ite_false,ite_true] <;> exact .zero
    intro a
    have yes:((plan r δ).desk.s.g.role i=.plus)=(role x.pre i=.plus):=by
      apply propext;rw [rank,a];simp
    rw [ite_eq_right (by rw [a];decide)] at ca
    have p:=prior (Scatter.away r m).1
    cases plus
    · change Reads h ρ (readAt 17) (bit ((plan r δ).desk.s.candidate i))
      change get h .gram 8 17 i=bit ((X₀).desk.s.candidate i) at p
      rw [ca,←p];exact Chrono.Tint.read8 c si (by decide)
    change Reads h ρ (readAt 15) (bit (decide ((plan r δ).desk.s.g.role i=.plus)))
    simp only [yes]
    change get h .gram 8 15 i=bit (decide (role x.pre i=.plus)) at p
    rw [←p];exact Chrono.Tint.read8 c si (by decide)
  rw [Chrono.block,ite_eq_right on,Int.natCast_zero] at row
  rw [tags,ite_eq_right on]
  unfold sideE
  apply row.yes
  have a:a₀≤N:=WordOrbit.Packed.spare live
  have bound:=sp.down (show a₀+1≤N+1 by omega)
  have fresh:Reads h ρ (Ingest.inc .tj) (a₀+1:Nat):=.raw (Ingest.Const.incAt c _ st.tip bound) (by decide)
  cases paid <;> cases plus
  · exact .zero
  · exact .zero
  · exact Reads.equal c (.reg si) fresh si.small bound
  exact .zero

#print axioms side
end Hue
end WordAudit.Schur
