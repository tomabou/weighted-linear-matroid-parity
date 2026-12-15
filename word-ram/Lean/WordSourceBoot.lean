import WordSourceEntry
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

/-- Exact instruction interpreter, stopping on the first non-step.
For this preamble only, the stop at program length is a handoff. -/
def untilExit (c : Ctrl F P → Op (Ctrl F P) F Answer) : Nat → Ctrl F P → Ctrl F P
  | 0,x => x
  | n+1,x => match c x with
    | .step z => untilExit c n z
    | _ => x

theorem atEnd {x : Ctrl F P} {c : Ctrl F P → Op (Ctrl F P) F Answer} {n : Nat}
    (tr : Segment c x y n) (done : c y=.abort) {fuel : Nat} (room : n≤fuel) :
    untilExit c fuel x=y := by
  induction tr generalizing fuel with
  | stay x => cases fuel <;> simp [untilExit,done]
  | go eq _ ih =>
    cases fuel with
    | zero => omega
    | succ n => rw [untilExit,eq];exact ih done (by omega)

def initCode (T : TensorBlocks.Table) := readyBody T PriceBank.program
def boot (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) :=
  untilExit (PortController.step (initCode T) sc u) (preambleCost 4 u.m u.n) u.start

theorem stopAt {code : Program} (sc : Scalars P) (u : Input F P) (e : y.pc = addr code) :
    PortController.step code sc u y = .abort := by
  have size : (PortController.program code).length = addr code := by rw [progEq,List.length_append];rfl
  unfold PortController.step ParityCode.code
  rw [e,←size]
  simp only [List.getD,List.getElem?_eq_none (Nat.le_refl _)]
  rfl

theorem bootPath (T : TensorBlocks.Table) (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (big : 4≤u.m) :
    (∃ j, Segment (PortController.step (initCode T) sc u) u.start (boot T sc u) j ∧
       j≤preambleCost 4 u.m u.n ∧ (boot T sc u).pc=addr (initCode T)) ∧
      Good T sc u (boot T sc u) := by
  obtain ⟨x,h,y,j,tr,room,pc,fresh⟩ := fullStart T PriceBank.program 4 [] sc legal even big PriceBank.uniform
  rw [List.append_nil] at tr
  have e : boot T sc u=y := atEnd tr (stopAt sc u pc) room
  rw [e]
  exact ⟨⟨j,tr,room,pc⟩,valid (PortWeighted.started pc fresh)⟩

def two (sc : Scalars P) (u : Input F P) : Answer :=
  match FiveMachine.run (PortPivot.machine [] sc u) (220*u.m*u.n) u.start with
  | .returned a _ => a
  | _ => none

theorem twoPath (sc : Scalars P) (legal : u.Legal) (rank : u.m=2) :
    (∃ j, ParitySquare.Walk (PortPivot.machine [] sc u) u.start j (two sc u) ∧ j≤220*u.m*u.n) ∧
      u.right (two sc u) := by
  obtain ⟨x,p,v,hx,hp⟩ := fullNext (PortPivot.branch []) sc legal (by omega)
  obtain ⟨t,ht,w,right⟩ := rankTwoExit [] sc hx rank
  have walk := chain v w
  have lim : t+p ≤ 220*u.m*u.n := by have := PortPivot.prefixCost legal.1 legal.2.1 hp;omega
  have res := FiveMachine.run_iff.mpr ⟨walk,lim⟩
  unfold two
  rw [res]
  exact ⟨⟨_,walk,lim⟩,right⟩

#print axioms bootPath
#print axioms twoPath
end Source
end WordRelative
