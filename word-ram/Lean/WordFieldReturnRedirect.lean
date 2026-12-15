import WordFieldReturnCash
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder RebuildGraftDual ParityShieldTerm
open ForestLine (Touch)
open RebuildMove (bud tip)
open ParityShieldPort (depth)
variable {F P : Type} [Lean.Grind.Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (ParityPrice.Lex P)} {i j l k x g r d : Nat} {m : k ∈ b.w.keys}
  {δ : ParityPrice.Lex P}

theorem newlyAltered (br : Border (retired b k m) b k)
    (hr : r ∈ (retired b k m).w.panel) (hg : g ∈ (retired b k m).w.panel)
    (old : Touch (retired b k m).M r g) (gone : ¬Touch b.M r g)
    (closed : ¬Touch b.M r (tip b.w k)) :
    Touch b.M r (bud b.w k) ∧ Touch b.M (tip b.w k) g := by
  unfold bud tip
  unfold tip at closed
  rcases old with old|old
  · have diff : schur b.M (R b k) (C b k) r g ≠ b.M r g := by
      rw [show schur b.M (R b k) (C b k) r g = _ from br.sch r hr g hg]
      exact fun h => gone (.inl (fun z => old (h.trans z)))
    obtain ⟨u,v⟩ := RebuildGraftDual.changed diff
    split
    · exact ⟨.inl u,.inl v⟩
    · rw [ite_eq_right ‹_›] at closed
      exact False.elim (closed (.inl u))
  have diff : schur b.M (R b k) (C b k) g r ≠ b.M g r := by
    rw [show schur b.M (R b k) (C b k) g r = _ from br.sch g hg r hr]
    exact fun h => gone (.inr (fun z => old (h.trans z)))
  obtain ⟨u,v⟩ := RebuildGraftDual.changed diff
  split
  · rw [ite_eq_left ‹_›] at closed
    exact False.elim (closed (.inr v))
  · exact ⟨.inr v,.inr u⟩

variable [LE P] [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P}


end BoardCalendar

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


open RebuildBorderShape (insidePanel)

theorem preOnly (cash:Station.Cascade l B k g r mk sc δ q pool e p xs cells G t' d' out) :
    let Z:=(l.openArm B k mk δ q pool r p xs).shade cells
    let a:=l.desk.s
    Log.mustFold Z.desk p r=true ↔
      (half sc (a.g.h r-a.origin)+half sc (a.g.h (bud B.w k)-a.origin)=δ-a.origin ∧
       e=g ∧ Touch B.M r (bud B.w k)):=by
  intro Z a
  have Bk:=cash.paid
  have led:=cash.thread.arm
  have obs:=testCash cash
  have tt:=obs.2.2
  rw [tt]
  apply and_congr_right
  intro price
  have eq:(a.bump δ).g.h r+(a.bump δ).g.h (bud B.w k)=0:=by
    rw [Book.bumpSend obs.1,Book.bumpSend obs.2.1]
    have hr:=halves sc (a.g.h r-a.origin)
    have hd:=halves sc (a.g.h (bud B.w k)-a.origin)
    grind only
  by_cases fwd:e=g
  · obtain ⟨hr,hg,notip⟩:=Bk.neg.locates Bk.old Bk.chart mk
    have live:=insidePanel Bk.br.toExt led.exit
    have cost:BoardHeight.h B p=BoardHeight.h B g:=by
      have pass:=led.tight
      rw [fwd] at pass
      rw [←Bk.map live,←Bk.map (insidePanel Bk.br.toExt hg),led.weight]
      change (a.bump δ).g.h r+(a.bump δ).g.h g=0 at pass
      change (a.bump δ).g.h (bud B.w k)=(a.bump δ).g.h g
      grind only
    have clear:=Bk.neg.noOther Bk.old Bk.chart mk live led.target
      (fun same=>led.distinct (fwd.trans same.symm)) cost
    constructor
    · exact fun hit=>⟨fwd,(newlyAltered Bk.br hr led.exit hit clear notip).1⟩
    rintro ⟨_,touch⟩
    have pivot:=led.pivot
    rw [←Bk.chart.matrix] at touch pivot clear
    exact redirect Bk.chart Bk.old.sparse Bk.br hr led.exit touch.symm pivot clear
  · have miss:=Or.resolve_left cash.thread.choice fwd
    exact iff_of_false miss (fun h=>fwd h.1)

#print axioms preOnly
end WordAudit.Schur

