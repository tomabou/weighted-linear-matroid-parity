import WordReleaseFlags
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


namespace Layer
open WordOrbit.Address (advance fresh atOld)
open ParityLayout (dr dc)
open Sweeper (Pass)
local notation "DR" => Prod.fst (x.book.link k)
local notation "DC" => Prod.snd (x.book.link k)
local notation "G₁" => x.line.desk.shelf

def row (x:Sheet F P) (k:Nat):=if parent x.pre.line x.book k∈x.pre.line.desk.shelf.rows then x.pre.stamp else x.pre.stamp+1
def col (x:Sheet F P) (k:Nat):=if parent x.pre.line x.book k∈x.pre.line.desk.shelf.rows then x.pre.stamp+1 else x.pre.stamp

theorem layers {src dst:Frontline F P}
    (s:Pass sc u w src l₀ dst):dst.desk.shelf.B=src.desk.shelf.B ∧ dst.desk.shelf.N=src.desk.shelf.N ∧
    dst.desk.shelf.D=src.desk.shelf.D ∧ dst.desk.shelf.E=src.desk.shelf.E:=by
  induction s with
  | stop=>exact ⟨rfl,rfl,rfl,rfl⟩
  | more v _ ih=>cases v <;>exact ih

theorem eraseMap {L:List Nat} {f:Nat→Nat} (m:k∈L)
    (d:(L.map f).Nodup): (L.erase k).map f=(L.map f).filter (· != f k):=by
  induction L with
  | nil=>simp at m
  | cons a L ih=>
    rw [List.map_cons,List.nodup_cons] at d
    by_cases eq:a=k
    · subst a
      rw [List.erase_cons_head,List.map_cons,←(List.nodup_cons.mpr d).erase_eq_filter,List.erase_cons_head]
    have rem: k∈L:=(List.mem_cons.mp m).resolve_left (Ne.symm eq)
    have lt:f a≠f k:=fun h=>d.1 (h.symm ▸ List.mem_map_of_mem rem)
    simp [List.erase_cons_tail (by simpa using eq : ¬(a==k)=true),ih rem d.2,lt]

theorem shape (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) X₀) (line:y.line=ticket.result.front):
    let hot:=ticket.result.spent
    y.line.desk.shelf.B=(G₁).B ∧ y.line.desk.shelf.N=(G₁).N ∧
      y.line.desk.shelf.D=(if hot then [row x k] else [])++((G₁).D.filter (· != DR)) ∧
      y.line.desk.shelf.E=(if hot then [col x k] else [])++((G₁).E.filter (· != DC)):=by
  intro hot
  let st:=r.pre.state.mounted.st
  let B:=st.shiftBoard δ
  let pool₀:=Station.splitPool u x.book k x.routes
  let pair:=wayPoint r δ
  let xs₀:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
  let g:=plan r δ
  have ht:=(Thread.table (s:=(s₀).before B δ) (b:=B) (m:=r.sites.mem) (xs:=xs₀)
    (q:=Q) (δ:=δ) (p:=pair.2) (r:=P₀) (pool:=pool₀)).1
  obtain ⟨a,b,c,d⟩:=layers trail
  have hb:g.desk.shelf.B=(G₁).B:=(congrArg Shelf.B ht).trans a
  have hn:g.desk.shelf.N=(G₁).N:=(congrArg Shelf.N ht).trans b
  have hd:g.desk.shelf.D=dr (Station.forgetKey x.book k).ds:=congrArg Shelf.D ht
  have he:g.desk.shelf.E=dc (Station.forgetKey x.book k).ds:=congrArg Shelf.E ht
  have nodup:=st.armed.ready.live.sparse.1
  rw [Shelf.axes,Shelf.rows,Shelf.cols,st.escrow.layout.1,st.escrow.layout.2] at nodup
  have eg:g.desk.shelf.D=(G₁).D.filter (· != DR):=by
    rw [hd,←c,st.escrow.layout.1]
    unfold dr Books.ds Station.forgetKey
    simp only [List.map_map]
    apply eraseMap r.sites.mem
    simpa only [dr,List.map_map,Books.ds] using! nodup.of_append_left.of_append_right
  have eh:g.desk.shelf.E=(G₁).E.filter (· != DC):=by
    rw [he,←d,st.escrow.layout.2]
    unfold dc Books.ds Station.forgetKey
    simp only [List.map_map]
    apply eraseMap r.sites.mem
    simpa only [dc,List.map_map,Books.ds] using! nodup.of_append_right.of_append_right
  have st₀:(g.desk.tag g.fork a₀ (a₀+1)).stem=some P₀:=Log.closedStem
  have ans:y.line.desk=if hot then g.desk.clip g.fork a₀ (a₀+1) else g.desk:=resultDesk r old line
  have side:P₀∈g.desk.shelf.rows ↔ P₀∈(X₀).desk.shelf.rows:=priorSide r event old
  rw [ans];split
  next on=>
    simp only [Desk.clip,Shelf.applyClip,st₀]
    by_cases h:P₀∈g.desk.shelf.rows
    · simp only [ite_eq_left h,row,col,ite_eq_left (side.mp h)];exact ⟨hb,hn,congrArg (List.cons _) eg,congrArg (List.cons _) eh⟩
    simp only [ite_eq_right h,row,col,ite_eq_right (fun e=>h (side.mpr e))]
    exact ⟨hb,hn,congrArg (List.cons _) eg,congrArg (List.cons _) eh⟩
  exact ⟨hb,hn,eg,eh⟩

theorem unused (trail:Pass sc u x.book x.line (Sweeper.order x.line) X₀):
    a₀∉axes x ∧ a₀+1∉axes x:=by
  obtain ⟨b,n,d,e⟩:=layers trail
  have ax:axes x=axes x.pre:=by
    unfold axes Shelf.axes Shelf.rows Shelf.cols
    rw [b,n,d,e]
  rw [ax]
  exact ⟨fun m=>Nat.lt_irrefl _ (Desk.spareGt m),fun m=>by have l:a₀+1<a₀:=Desk.spareGt m;omega⟩

theorem addition (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) X₀) (line:y.line=ticket.result.front):
    fresh x y=if ticket.result.spent then [row x k,col x k] else []:=by
  obtain ⟨b,n,d,e⟩:=shape r event old trail line
  obtain ⟨ht,hd⟩:=unused trail
  have gone (ys:List Nat) (v:ys⊆axes x):ys.filter (fun i=>i∉axes x)=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m
    obtain ⟨u,p⟩:=List.mem_filter.mp m
    exact (_root_.of_decide_eq_true p : i∉axes x) (v u)
  have b₀:=gone (G₁).B (fun _ m=>List.mem_append_left _ (List.mem_append_left _ m))
  have n₀:=gone (G₁).N (fun _ m=>List.mem_append_right _ (List.mem_append_left _ m))
  have dgone:=gone ((G₁).D.filter (· != DR)) (fun _ m=>List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mp m).1))
  have e₀:=gone ((G₁).E.filter (· != DC)) (fun _ m=>List.mem_append_right _ (List.mem_append_right _ (List.mem_filter.mp m).1))
  unfold fresh
  change (y.line.desk.shelf.rows++y.line.desk.shelf.cols).filter _=_
  rw [Shelf.rows,Shelf.cols,b,n,d,e]
  simp only [List.filter_append,b₀,n₀,dgone,e₀]
  cases ticket.result.spent <;> by_cases s:P₀∈(X₀).desk.shelf.rows <;> simp [row,col,s,ht,hd]

theorem slots (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (trail:Pass sc u x.book x.line (Sweeper.order x.line) X₀) (line:y.line=ticket.result.front)
    (on:ticket.result.spent=true) (name:Nat→Nat) (top:Nat):
    advance x y name top (row x k)=top ∧ advance x y name top (col x k)=top+1:=by
  obtain ⟨ht,hd⟩:=unused trail
  unfold WordOrbit.Address.advance
  rw [addition r event old trail line,on]
  by_cases s:P₀∈(X₀).desk.shelf.rows <;> simp [row,col,s,ht,hd]

#print axioms shape
#print axioms addition
#print axioms slots
end Layer
end WordAudit.Schur
