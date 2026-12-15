import WordAuditPairDirect
import WordGaugePatch
import WordClockMin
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
local notation "cut" => List.length (prelude front t)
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

/-- A release tests exactly the *two old sender halves*. The new endpoint
    p need not be registered to decide whether the latch is triggered. -/
theorem testCash (cash:Station.Cascade l B k g r mk sc δ q pool e p xs cells G t' d' out) :
    let Z:=(l.openArm B k mk δ q pool r p xs).shade cells
    let a:=l.desk.s
    a.g.role r=.plus ∧ a.g.role (bud B.w k)=.plus ∧
    (Log.mustFold Z.desk p r=true ↔
      (half sc (a.g.h r-a.origin)+half sc (a.g.h (bud B.w k)-a.origin)=δ-a.origin ∧
       Touch (retired B k mk).M r p)):=by
  intro Z a
  have rr:a.g.role r=.plus:=(cash.paid.neg.parent cash.paid.old).1
  have dd:a.g.role (bud B.w k)=.plus:=((cash.paid.neg.single _).mpr rfl).1
  have prior:Z.desk.s.g.h=(l.desk.bump δ).s.g.h:=
    Thread.heights (s:=l) (δ:=δ) (q:=q) (pool:=pool) (xs:=xs) (r:=r) (p:=p) (m:=mk)
  have matrix:Z.desk.shelf.M=(retired B k mk).M:=
    Thread.matrix (s:=l) (q:=q) (pool:=pool) (xs:=xs) (r:=r) (p:=p) (δ:=δ) (m:=mk)
  refine ⟨rr,dd,?_⟩
  rw [Log.mustFold,decide_eq_true_eq,prior,matrix,cash.thread.arm.weight]
  change ((a.bump δ).g.h r+(a.bump δ).g.h (bud B.w k)=0 ∧ Touch (retired B k mk).M r p) ↔ _
  rw [Book.bumpSend rr,Book.bumpSend dd]
  have hr:=halves sc (a.g.h r-a.origin)
  have hd:=halves sc (a.g.h (bud B.w k)-a.origin)
  exact and_congr (by grind only) Iff.rfl

theorem pocketPatch {z:Log F P} {marks:Nat→Option Nat} {kids:List Nat}
    {routes:Nat→List Nat} {w W:Books P} (cs:W.cs=w.cs.erase k)
    (sets:W.sets=w.sets) (link:W.link=w.link):
    let ans:=(Pocket.put z marks pool W kids xs r p t' d' routes).result
    let born:Birth F P:=⟨z.desk,conduit r xs,t',d',r⟩
    ans.spent=Log.mustFold z.desk p r ∧
    (ans.spent=true→Patch w ans.book (some k) (some born)) ∧
    (ans.spent=false→Patch (F:=F) w ans.book (some k) none):=by
  intro ans born
  have f:WordOrbit.Stamp.fresh z.desk (conduit r xs) t' d'=some born:=by
    rw [WordOrbit.Stamp.fresh,Log.closedStem];rfl
  have a:=WordOrbit.Stamp.latch z.desk (conduit r xs) t' d'
    (w:=w) (W:=W) (loss:=some k) cs sets link
  rw [f] at a
  unfold ans Pocket.put Settlement.done
  split
  next hot=>exact ⟨hot.symm,fun _=>a,fun e=>nomatch e⟩
  next cold=>exact ⟨(Bool.eq_false_iff.mpr cold).symm,(fun e=>nomatch e),
    fun _=>⟨cs,fun _ _=>⟨congrFun sets _,congrFun link _⟩,fun _ e=>nomatch e⟩⟩

theorem settledPatch (r:Realized sc u x k tx)
    (old:RoundState.Release r.pre.state l δ t' d' k ticket):
    let B:=r.pre.state.mounted.st.shiftBoard δ
    let pool:=Station.splitPool u x.book k x.routes
    let p:=(BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).2
    let xs:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
    let cells:=Station.dictionary X₀ x.book k Q pool
    let Z:=((l.before B δ).openArm B k r.sites.mem δ Q pool P₀ p xs).shade cells
    let born:Birth F P:=⟨Z.desk,conduit P₀ xs,t',d',P₀⟩
    ticket.result.spent=Log.mustFold Z.desk p P₀ ∧
    (ticket.result.spent=true→Patch x.book ticket.result.book (some k) (some born)) ∧
    (ticket.result.spent=false→Patch (F:=F) x.book ticket.result.book (some k) none):=by
  have take:=old.cash
  simp only [Station.pull,old.selected,dite_eq_left old.mature.1,Option.some.injEq] at take
  rw [←take]
  unfold Station.withPages
  simp only [Log.present (s:=l) (b:=r.pre.state.mounted.st.shiftBoard δ) (k:=k) (m:=old.mature.1) (δ:=δ)]
  exact pocketPatch (k:=k) (w:=x.book) rfl rfl rfl
#print axioms testCash
#print axioms settledPatch
end WordAudit.Schur

