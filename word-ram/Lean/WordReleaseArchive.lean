import WordReleaseScratch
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


namespace Scratch
open Chrono.Tint.Alumni (vacant vacantE)
open Chrono.Relay.Wing (bankAt recall)
open WordWide (lit)
open WordAudit.Pairs.Build (back linkAt pickLive Gets)


structure Alias (h:Mem b) (s:Frontline F P) (name:Nat→Nat):Prop where
  inv:∀i∈s.desk.shelf.axes,get h .gram 27 12 (name i)=i
  fwd:∀i∈s.desk.shelf.axes,get h .gram 27 13 i=name i

theorem Alias.move {h':Mem b} (v:Alias h X name)
    (eq:∀j l,get h' .gram 27 j l=get h .gram 27 j l):Alias h' X name:=
  ⟨fun i m=>(eq _ _).trans (v.inv i m),fun i m=>(eq _ _).trans (v.fwd i m)⟩

def copy (j:Nat):WordRAM.Cmd:=.loop .inner (.reg .terms)
  (.store .gram (lit 27) (lit j) (.reg .inner) (.load .gram (lit 8) (lit j) (.reg .inner)))

theorem copies (cfg:Const ρ) (cap:atReg ρ .terms N) (sm:j≤13):
    ∃out,Exec h ρ (copy j) out (4+N*(55+(1+2*j)+1+(17+(1+2*j)+1+1)+1+3)) ∧
      Chrono.Frame h out 27 j ∧ ∀l<N,get out .gram 27 j l=get h .gram 8 j l:=by
  refine GaugeClass.loop cap
    (fun n y=>Chrono.Frame h y 27 j ∧ ∀l<n,get y .gram 27 j l=get h .gram 8 j l)
    ⟨Chrono.Frame.id,by simp⟩ ?_
  rintro i mi z ⟨f,d⟩
  have c:Const (bind ρ .inner i):=⟨cfg.one,cfg.neg,cfg.space⟩
  have si:=cap.small.down (Nat.le_of_lt mi)
  have ix:atReg (bind ρ .inner i) .inner i:=one_bound si
  have src:=Eval.load (a:=.gram) (c.literal (h:=z) (8:Nat) (by decide))
    (c.literal j (by omega)) (var_read ix)
  refine ⟨_,.store (c.literal (27:Nat) (by decide)) (c.literal j (by omega)) (var_read ix) src,
    f.put i _,?_⟩
  intro l hl
  rw [read_put _ _ _ (cfg.space.down (by decide)) (cfg.space.down (by omega)) (si.down (by omega)) _ _ _ src.fits]
  by_cases eq:l=i
  · subst l
    rw [ite_eq_left (by simp),f.gr _ (cfg.space.down (by decide)) _ (cfg.space.down (by omega)) (.inl (by decide))]
  rw [ite_eq_right (by omega),d _ (by omega)]

theorem elseAt {u:Nat} (f:Chrono.Frame h prior 27 u) (j:Nat) (sm:Small b j) (ne:j≠27) (l t:Nat):
    get prior .gram j l t=get h .gram j l t:=by
  have v:Small b (WordRAM.idx b l).val:=(WordRAM.idx b l).isLt
  have u:=f.gr j sm _ v (.inl ne) t
  have eq:WordRAM.idx b (WordRAM.idx b l).val=WordRAM.idx b l:=Fin.ext (idx_eq v)
  unfold WordRAM.get at u;rw [eq] at u;exact u

structure Else (h o:Mem b):Prop where
  gr:∀j,Small b j→j≠27→∀k l,get o .gram j k l=get h .gram j k l
  dg:o .digit=h .digit

def archive:WordRAM.Cmd:=.both scratch (.both (copy 12) (copy 13))

theorem signed (cfg:Chrono.Trail.Args ρ N e i p) (a:Nest.Tabs h N x.book)
    (r:k∈x.book.cs) (sp:Small b (N+2)) (hidden:get h .gram 8 26 (N+2)=k)
    (live:Chrono.Present h N (axes x.pre)) (safe:∀l∈axes x.pre,l<N)
    (decoder:Aim h X₀ name N):
    ∃out cost,Exec h ρ archive out cost ∧ cost≤2009+400*N ∧
      Else h out ∧ Saved out x k i p e ∧ Alias out X₀ name:=by
  obtain ⟨p₀,n,go,bound,f,d⟩:=active cfg a r sp hidden live safe
  obtain ⟨a₁,l,g,u⟩:=copies (h:=p₀) cfg.toConst cfg.len (j:=12) (by decide)
  obtain ⟨a₂,m,w,y⟩:=copies (h:=a₁) cfg.toConst cfg.len (j:=13) (by decide)
  have sm:=cfg.space
  have m₈:=sm.down (show 8≤66 by decide)
  have m₂₇:=sm.down (show 27≤66 by decide)
  refine ⟨a₂,_,.both go (.both l m),by omega,⟨?_,?_⟩,d.move ?_,?_,?_⟩
  · intro j sj ne l v
    rw [elseAt w j sj ne,elseAt g j sj ne,elseAt f j sj ne]
  · rw [w.other _ (by decide),g.other _ (by decide),f.other _ (by decide)]
  · intro l;rw [w.gr _ m₂₇ _ (sm.down (by decide)) (.inr (by decide)),g.gr _ m₂₇ _ (sm.down (by decide)) (.inr (by decide))]
  · intro j mj
    rw [w.gr _ m₂₇ _ (sm.down (by decide)) (.inr (by decide)),u _ (decoder.dest _ mj),
      f.gr _ m₈ _ (sm.down (by decide)) (.inl (by decide)),(decoder.decode _ mj).inv]
  intro j mj
  rw [y _ (decoder.live _ mj),g.gr _ m₈ _ (sm.down (by decide)) (.inl (by decide)),
    f.gr _ m₈ _ (sm.down (by decide)) (.inl (by decide)),(decoder.decode _ mj).fwd]

theorem Else.payload (f:Else h prior) (sm:Small b 66) (pay:Payload h N u x k e tx birth):
    Payload prior N u x k e tx birth:=by
  have u₂:=f.gr 2 (sm.down (by decide)) (by decide)
  have u₅:=f.gr 5 (sm.down (by decide)) (by decide)
  have u₇:=f.gr 7 (sm.down (by decide)) (by decide)
  have u₈:=f.gr 8 (sm.down (by decide)) (by decide)
  have u₁₄:=f.gr 14 (sm.down (by decide)) (by decide)
  have v:Live prior N birth.desk.s:=by
    refine ⟨fun k sk=>by rw [u₈];exact pay.live.toTable k sk,?_,pay.live.room⟩
    intro i mi;unfold Chrono.Relay.parent Chrono.Relay.key;rw [u₈];exact pay.live.valid i mi
  have a:=pay.table
  exact ⟨⟨fun _ m=>(u₁₄ _ _).trans (pay.roster.left _ m),fun _ m=>(u₁₄ _ _).trans (pay.roster.right _ m),
    fun _ m=>(u₁₄ _ _).trans (pay.roster.keys _ m),(u₅ _ _).trans pay.roster.count⟩,
    ⟨⟨fun _ m=>(u₂ _ _).trans (a.all.first _ m),fun _ m=>(u₂ _ _).trans (a.all.last _ m),
      fun _ m _ l=>(u₇ _ _).trans (a.all.bits _ m _ l)⟩,a.sides,(u₅ _ _).trans a.count,
        fun _ _ m=>(u₁₄ _ _).trans (a.key _ _ m)⟩,
    ⟨(u₈ _ _).trans pay.children.count,fun _ _ m=>(u₈ _ _).trans (pay.children.values _ _ m)⟩,
    ⟨fun _ m=>(u₂ _ _).trans (pay.old.left _ m),fun _ m=>(u₂ _ _).trans (pay.old.right _ m),pay.old.bound⟩,
    fun _ m=>(u₈ _ _).trans (pay.ready _ m),fun _ m=>(u₈ _ _).trans (pay.mixed _ m),v,
    (u₈ _ _).trans pay.side⟩

def keepData:List Native.Code:=[.execute false archive]

theorem atStep (front tail:List Native.Code) (room:Small b front.length)
    (args:Chrono.Trail.Args H.env N e i p) (pay:Payload H.main N u x k d' tx birth)
    (r:k∈x.book.cs) (sp:Small b (N+2)) (stash:Build.Hidden H.main N d' (grand u) k)
    (safe:∀l∈axes x.pre,l<N) (decoder:Aim H.main X₀ name N)
    (dims:SavedDims H.main R L idx) (wire:Wired H.main birth.desk.s)
    (shade:Nest.Axis H.main N (Nest.shield x.book k x.book.cs)):
    ∃out cost, Native.Run C I (front++keepData++tail) (atPC σ H front.length)
      (.step (atPC σ {H with main:=out} (front.length+1))) cost ∧ cost≤2010+400*N ∧
      Else H.main out ∧ Saved out x k i p e ∧ Alias out X₀ name ∧
      Payload out N u x k d' tx birth ∧ Build.Hidden out N d' (grand u) k ∧
      SavedDims out R L idx ∧ Wired out birth.desk.s ∧ Nest.Axis out N (Nest.shield x.book k x.book.cs):=by
  obtain ⟨out,q,exec,le,f,d,a⟩:=signed args pay.table r sp stash.rem pay.ready safe decoder
  have m:=f.gr 8 (args.space.down (by decide)) (by decide)
  have n:=f.gr 29 (args.space.down (by decide)) (by decide)
  refine ⟨out,q+1,?_,by omega,f,d,a,f.payload args.space pay,
    ⟨(m _ _).trans stash.off,(m _ _).trans stash.size,(m _ _).trans stash.rem⟩,
    ⟨(n _ _).trans dims.first,(n _ _).trans dims.next,(n _ _).trans dims.last⟩,
    fun i mi=>?_,fun i mi=>(m _ _).trans (shade i mi)⟩
  · have first:Native.fetch (front++keepData++tail) (go σ front.length)=.execute false archive:=by
      simp only [Native.fetch,go,idx_eq room]
      exact WordBootCell.embedded front keepData tail 0 (by decide)
    have next:Ordinary.next (go σ front.length)=go σ (front.length+1):=by
      simp only [Ordinary.next,go,idx_eq room]
    change Native.Run _ _ _ _ (.step ⟨go σ (front.length+1),_⟩) _
    rw [←next]
    apply Native.Run.one
    unfold Native.Tick
    simp only [atPC,first]
    exact .execute exec
  unfold Chrono.Tint.Entry.view;rw [m];exact wire i mi

#print axioms signed
#print axioms atStep
end Scratch
end WordAudit.Schur
