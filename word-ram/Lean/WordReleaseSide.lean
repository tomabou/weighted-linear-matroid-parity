import WordReleasePlanning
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



open ParityLayout (dr dc)
local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log

theorem priorSide (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket):
    P₀∈(plan r δ).desk.shelf.rows ↔ P₀∈(X₀).desk.shelf.rows:=by
  have same:(s₀).desk=(X₀).desk:=rfl
  let st:=r.pre.state.mounted.st
  let B:=st.shiftBoard δ
  let pool₀:=Station.splitPool u x.book k x.routes
  let pair:=wayPoint r δ
  let xs₀:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
  let cells₀:=Station.dictionary X₀ x.book k Q pool₀
  let G₁:=(x.book.tick (X₀).desk (X₀).mark δ).wires ((X₀).desk.bump δ)
  have hand:Station.Cascade ((s₀).before B δ) B k G₀ P₀ r.sites.mem sc δ Q pool₀ pair.1 pair.2
      xs₀ cells₀ G₁ a₀ (a₀+1) ticket.result.front.desk.s:=old.releasedCascade event same
  have ht:=(Thread.table (s:=(s₀).before B δ) (b:=B) (m:=r.sites.mem) (xs:=xs₀)
    (q:=Q) (δ:=δ) (p:=pair.2) (r:=P₀) (pool:=pool₀)).1
  have rows:(plan r δ).desk.shelf.rows=(X₀).desk.shelf.B ++ dr (Station.forgetKey x.book k).ds:=
    congrArg Shelf.rows ht
  have cols:(plan r δ).desk.shelf.cols=(X₀).desk.shelf.N ++ dc (Station.forgetKey x.book k).ds:=
    congrArg Shelf.cols ht
  have sub:(Station.forgetKey x.book k).ds.Sublist x.book.ds:=List.erase_sublist.map _
  have perm:(plan r δ).desk.shelf.axes.Perm (Scatter.remain u x k):=(Scatter.agreement r same hand.paid).1
  have root:P₀∈(plan r δ).desk.shelf.axes:=perm.mem_iff.mpr
    (survived st r.sites.mem r.sites.pay r.pre.state.mounted.stock.cab).2.1
  constructor
  · rw [rows,Shelf.rows,st.escrow.layout.1]
    intro m;exact ((sub.map Prod.fst).append_left _).subset m
  intro original
  rcases List.mem_append.mp root with m|m
  · exact m
  have no:P₀∈(X₀).desk.shelf.cols:=by
    rw [cols] at m
    rw [Shelf.cols,st.escrow.layout.2]
    exact ((sub.map Prod.snd).append_left _).subset m
  exact False.elim (Shelf.noCross st.armed.ready.live.sparse original no)
#print axioms priorSide
end WordAudit.Schur
