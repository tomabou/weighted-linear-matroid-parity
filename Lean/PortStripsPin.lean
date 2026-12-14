import PortStripsInstall
import PortStripsCache
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 280000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}

def pin (t : Table) :=
  ((PortRole.recover t ;;ₚ PortRoster.prep t) ;;ₚ commands [.mov 40 36,.plus 40 1 55]) ;;ₚ
  block [.get 40 40]

theorem pinRun (sc : Scalars P) (plan : Plan t u R x r a) (wide : 128≤header t)
    (held : x.index (scratch u.n R)=i) :
    ∃ y,Runs sc u (pin t) x y (223*physical u.n+66) ∧ Quiet x y ∧
      y.index 1=physical u.n ∧ y.index 10=queueBase t u ∧ y.index 12=extent t u ∧
      y.index 16=1 ∧ y.index 36=R ∧ y.index 40=i := by
  obtain ⟨v,c,f,g,a⟩ := PortRole.recoverRun sc plan.space
  have fix : PortRefresh.Resident t u R x v := fun _ a=>f.same _ (by omega)
  obtain ⟨w,d,h,p⟩ := PortRoster.prepRun sc (fix.metadata plan.arena plan.space).2.toLayout
  have e : Quiet x w := by
    refine ⟨?_,h.val.trans f.val,fun _ _=>congrFun (h.field.trans f.field) _,h.res.trans f.res⟩
    intro j b
    refine (h.same _ (by omega)).trans ?_
    rcases b with m|m|m
    · exact f.same _ (by omega)
    · exact a _ (by omega) (by omega)
    exact f.same _ (by omega)
  have dim := (e.keep 1 (by decide)).trans plan.size
  have ar := (h.same 36 (by decide)).trans (g.trans plan.arena.first)
  let z := endAt w [.mov 40 36,.plus 40 1 55]
  have quiet : Quiet x z := by
    simp only [z,endAt,Word.eval,jumped]
    repeat' apply Quiet.set (ok:=by decide)
    exact e
  have addr : z.index 40=scratch u.n R := by
    change w.index 36+w.index 1*55=_
    rw [dim,ar,Nat.mul_comm _ 55];rfl
  let y := setI z 40 (z.index (z.index 40))
  refine ⟨y,(((c.seq d).seq (commandsRun sc u w [.mov 40 36,.plus 40 1 55] rfl)).seq
    (straight sc u z [.get 40 40])).mono ?_,quiet.set _ (i:=40) (by decide),
    dim,p.left,p.memory,p.one,ar,?_⟩
  · change 120*physical u.n+36+1+(45*physical u.n+25)+(1+(w.index 1*58+2+0))+1≤_
    rw [dim];omega
  have geo := plan.geo wide
  change z.index (z.index 40)=i
  rw [addr,quiet.keep _ (by unfold scratch;omega),held]

#print axioms pinRun
end PortStrips
