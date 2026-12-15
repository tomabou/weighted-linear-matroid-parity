import WordFieldSchedule
import WordAliasInit
import WordAliasContest
import WordClockTax
import WordClockCursor
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads host : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}


namespace Fine

open WordClockMin (task misses)
open WordAudit.Clock (cost bundle core paidCore)
open WordAudit.Clock.Agenda (sortCharge)
open FiveIndexCost (counter)

/-- Concrete local host allowance. Includes the verified per-use routines,
plus explicit reserves for alias/pointer allocation and repair. Does not
assert that all pieces have been assembled into a single Driver yet. -/
def meter (x:Sheet F P) (r w:Nat) :=
  let t:=task x
  let d:=FiveScanFast.height t
  let n:=t.xs.length
  let s:=(FiveScan.run t).misses.length
  4*sortCharge r w d n +
  4*n*(5+d*(274+2427*r+209*w)) +
  (x.book.cs.length + (WordClockTrace.contests t).length)*(268+2427*r+209*w) +
  (164+31*(6*n+12)) +
  11*(2*n+s) +
  48*(4*10*n+8*(6*n+3)+4*3*n) +
  256*(n+s+FiveIndexCost.counter t)

theorem fitsClock (large:0<(task x).xs.length) (r w:Nat) :
    meter x r w ≤ core x r w := by
  let t:=task x
  let n:=t.xs.length
  let s:=(FiveScan.run t).misses.length
  have cap:896≤bundle r w:=by unfold bundle cost;omega
  have pay:=Nat.mul_le_mul_left (4*FiveIndexCost.allowance t+32*n) cap
  have st:FiveIndexCost.counter t+(6*n+s)≤FiveIndexCost.allowance t:=by
    unfold FiveIndexCost.allowance
    dsimp only
    rw [(FiveScanFast.agree t).1]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by unfold FiveScanFast.height;omega)) _
  have bound:(164+31*(6*n+12))+11*(2*n+s)+48*(4*10*n+8*(6*n+3)+4*3*n)+256*(n+s+FiveIndexCost.counter t)
      ≤(4*FiveIndexCost.allowance t+32*n)*bundle r w:=by
    apply Nat.le_trans _ pay
    have :0<n:=large
    omega
  unfold meter core
  dsimp only
  unfold n s t at bound
  omega

def alarm (x:Sheet F P) (g:Bill) (r w:Nat) :=
  if g.ticks=1 then meter x.pre r w else 0

def checks (x:Sheet F P) (g:Bill) :=
  if g.ticks=1 then FiveScan.reads (task x.pre) else 0

theorem clockTicket (tr:Debit v D y E g) (track:Tracked u x D)
    (legal:u.Legal) (a:Recipe .rect (2*k) (4*k+1)) (inv:Invoice F P) (R w:Nat) :
    sender a u x R w + doors u x inv.tick R w + alarm x g R w ≤
      schedule a u x inv R w+(misses x g).length*missFee u R w ∧
    checks x g ≤ 1+(misses x g).length := by
  unfold alarm checks
  by_cases tick:g.ticks=1
  · rw [ite_eq_left tick,ite_eq_left tick]
    have len:=(WordClockMin.law tr).size tick
    have z:=(WordAudit.sizes legal).1
    have count:(task x.pre).xs.length=2*(grand u+x.book.cs.length):=
      len.trans (RoundState.countAxes v.state.mounted.st v.state.even)
    have coreLimit:=paidCore tr track legal tick R w
    have metered:=Nat.le_trans (fitsClock (x:=x.pre) (by omega) _ _) coreLimit
    have bounded:128*grand u*missFee u R w≤128*grand u*missFee u R w*eventSlots inv:=
      Nat.le_mul_of_pos_right _ (by unfold eventSlots;omega)
    constructor
    · change meter x.pre R w≤128*grand u*missFee u R w+(misses x g).length*missFee u R w at metered
      unfold schedule;omega
    rw [FiveScan.reads,misses,ite_eq_left tick]
    cases (FiveScan.run (task x.pre)).winner <;>simp;omega
  rw [ite_eq_right tick,ite_eq_right tick]
  unfold schedule;omega

#print axioms clockTicket
end Fine
end WordRAM.FieldCPU

