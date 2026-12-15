import WordSourceReach
import WordPriceRun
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
variable {T : TensorBlocks.Table} {x y : Sheet F P} {D E : PortLedger.Record}
    {go : Rotor.Ready sc u x} {bill : Bill} {n : Nat}
    {c0 : Rotor.Cursor sc u} {inv : List (WordOrbit.Invoice F P)}
namespace Source


open WordSize
variable {W : Nat}

theorem seedWindow (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u)) (a : Axis.Integers sc u W) :
    let S := Axis.limit u.g W
    Window (mainAxis sc) (6*S) 0 (seed ok).x.line (seed ok).x.book ∧
      Tether (mainAxis sc) S u (seed ok).x.line ∧ (mainAxis sc).Small (3*S) (now (seed ok).x) := by
  obtain ⟨x,h,y,j,tr,room,pc,fresh⟩ := fullStart T PriceBank.program 4 [] sc legal even big PriceBank.uniform
  rw [List.append_nil] at tr
  have e : boot T sc u=y := atEnd tr (stopAt sc u pc) room
  let D := fromResume T h legal even
  have eq : (seed ok).x=initialSheet T sc u (trim D y) := by
    change initialSheet T sc u (clean u (boot T sc u))=_
    rw [e];rfl
  rw [eq]
  have ok' := WordRelative.normalized (PortWeighted.started pc fresh)
  have b := Axis.Integers.seed (D:=D) a
  have hist := (b.start ok' 0).stored
  refine ⟨⟨hist,fun _ m => (nomatch m),hist⟩,b.tether ok',?_⟩
  change (mainAxis sc).Small (3*Axis.limit u.g W) (-PortLaunch.signedTime D.u D.sc (trim D y))
  rw [PortLaunch.exactTime ok'.fresh.signed]
  exact b.stamp.neg

#print axioms seedWindow
end Source
end WordRelative
