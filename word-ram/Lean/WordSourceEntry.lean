import WordSourceDriver
import WordCoupon
import WordOrbit
import PortChartRoundEvent
namespace WordRelative
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk PortChart.Exit
open PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open ParityDefect (single)
open RebuildMove (bud tip)
open ForestLine.Executable.Desk (Response)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {l a : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

open ParityPriceRead ParityRoute
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : Lex P}


open PortController SinglePortStart PortChart PortEvent ParityMachine ParityRectRun
open ParityPriceDigits (count)
open Chronicle WordOrbit

open Reopen Reopen.Gauge Reopen.Gauge.Mixed
variable {y : Ctrl F P} {D : Job F P} {T : TensorBlocks.Table} {program : PortChart.Cmd}
namespace Source

def initialSheet (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (y : Ctrl F P) :
    Rotor.Sheet F P :=
  ⟨PortLaunch.frontline u sc T y,PortChart.Exit.initial u y,fun _ => [],fun _ _ => []⟩

theorem initialReady (a : PortWeighted.Started T program D y) :
    Rotor.Ready D.sc D.u (initialSheet T D.sc D.u y) ∧
    0<(initialSheet T D.sc D.u y).debt D.u ∧
    (initialSheet T D.sc D.u y).debt D.u + 2=D.u.m ∧
    ∃ E, Rotor.Tracked D.u (initialSheet T D.sc D.u y) E := by
  let s := PortLaunch.frontline D.u D.sc T y
  let w := PortChart.Exit.initial D.u y
  have op := OpenPhase.actual a
  have top : Ceiling s.desk w := by
    intro i _
    change PortLaunch.read D.u y i - 0 ≤ PortLaunch.read D.u y i
    grind
  have stock : SleepingStock s w := ⟨Cabinet.empty rfl,fun _ m => (nomatch m),top,fun _ m => (nomatch m)⟩
  have fol : Folios D.sc D.u s w (fun _ => []) :=
    ⟨Corresponds.launch T y,fun _ m => (nomatch m),fun _ m => (nomatch m)⟩
  have arc : Archive D.u s w (fun _ => []) (fun _ _ => []) :=
    ⟨⟨fun _ m => (nomatch m),fun _ _ _ _ _ _ m => (nomatch m)⟩,fun _ m => (nomatch m)⟩
  have inv : RoundInvariant D.sc D.u s w (fun _ => []) (fun _ _ => []) :=
    ⟨⟨op.base,op.free,stock⟩,D.even,rootsStart a,fol,fun _ m => (nomatch m),arc,
      fun _ m => (nomatch m),fun _ m => (nomatch m)⟩
  have paid : w.paidAll := fun _ m => (nomatch m)
  obtain ⟨p,f⟩ := Chronicle.start (u:=D.u) (w:=w) rfl
  refine ⟨⟨⟨inv,LivePrice.fromPaid paid⟩,.inl paid⟩,op.positive,?_,_,_,Chronicle.launch p f⟩
  change ParityDefect.defect (phase2 D.u (PortLaunch.bid D.u D.sc y)).B (PortChart.Exit.graph D.u)+2=D.u.m
  rw [PortLaunch.exactBid a.fresh.signed]
  exact a.defect

def clean (u : Input F P) (y : Ctrl F P) : Ctrl F P :=
  {y with value := fun a => if a < (16+64*u.n)+2*(64*u.n) then y.value a else 0}

def Good (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (y : Ctrl F P) :=
  let x := initialSheet T sc u (clean u y)
  Rotor.Ready sc u x ∧ 0<x.debt u ∧ x.debt u + 2=u.m ∧
    (∃ E, Rotor.Tracked u x E) ∧ Safe sc u x

theorem valid (a : PortWeighted.Started T program D y) : Good T D.sc D.u y := by
  obtain ⟨r,b,k,t⟩ := initialReady (WordRelative.normalized a)
  exact ⟨r,b,k,t,WordRelative.launch a.fresh.signed⟩

def seed (ok : Good T sc u y) : Rotor.Cursor sc u :=
  ⟨initialSheet T sc u (clean u y),ok.1,ok.2.1,ok.2.2.2.1⟩

theorem seedDebt (ok : Good T sc u y) (even : u.m%2=0) :
    (seed ok).x.debt u = 2*(u.m/2-2+1) := by
  have debt : (seed ok).x.debt u+2=u.m := ok.2.2.1
  have pos := (seed ok).busy
  omega

#print axioms valid
#print axioms seedDebt
end Source
end WordRelative
