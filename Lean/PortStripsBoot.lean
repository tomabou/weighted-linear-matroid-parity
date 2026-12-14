import PortStripsBatch
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read Word
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortRoster (Roster)
open PortScanArena (Arena Protected mark)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PortClockShift (code)
open ParityGuard (Role)
open PeelArray (Block)
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {u : Input F P}
  {R n i j k p q l m : Nat} {xs ys : List Nat} {r : Roster} {a : Desk F P}
open PortOrder (Emit spare pick pickRun)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {φ : Role} {ρ : Nat → Role}

open PortOrder (Pass Track)
open PortZero (lanes Queue)
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortRefresh (Plan Prices Filled tail)
open PortOrder (Word Quiet endAt commands commandsRun)
open PortChart.Replay (jumped)
open PortZero (root)
variable [DecidableEq P]


def prepare : List Word :=
  [.mov 56 36,.plus 56 1 32,.mov 49 36,.plus 49 1 48,.mov 73 49,
    .mov 54 36,.plus 54 1 368,.dec 54,.mov 55 36,.plus 55 1 416,.dec 55]

def setup (t : Table) :=
  (PortRole.recover t ;;ₚ commands prepare) ;;ₚ block [.get 54 54,.get 55 55]

theorem topT (n R) : tail n R true true=R+368*physical n := by
  simp only [tail,PortRefresh.head,PortRefresh.heap,PortRecordBank.start,PortRecordBank.top,
    physical,ite_true]
  omega

theorem topF (n R) : tail n R true false=R+416*physical n := by
  simp [tail,PortRefresh.head,PortRefresh.heap,PortRecordBank.start,PortRecordBank.top,physical]
  <;> omega

theorem getHigh (sc : Scalars P) (u : Input F P) (w : Ctrl F P)
    (first : w.index 54=tail u.n R true true-1)
    (second : w.index 55=tail u.n R true false-1) (lo : 128≤R) :
    let y := after sc w [.get 54 54,.get 55 55]
    ∀row,y.index (root row)=w.index (tail u.n R true row-1) := by
  intro y row
  cases row
  · change (setI w 54 (w.index (w.index 54))).index (w.index 55)=_
    rw [second,set_ne _ _ (by rw [topF]; omega)]
  change w.index (w.index 54)=_
  rw [first]

theorem setupRun (sc : Scalars P) (h : Plan t u R x r a) (wide : 128≤header t)
    (board : Board t u R a x) :
    ∃ y,Runs sc u (setup t) x y (1000*physical u.n+60) ∧ Quiet x y ∧ Window t u R a y ∧
      y.index 73=output u.n R ∧ y.index 49=output u.n R ∧
      ∀ row,y.index (root row)=x.index (tail u.n R true row-1) := by
  obtain ⟨v,r,g,o,z⟩ := PortRole.recoverRun sc h.space
  have q : Quiet x v := by
    refine ⟨?_,g.val,fun _ _=>congrFun g.field _,g.res⟩
    intro i b
    rcases b with low | eq | high
    · exact g.same _ (by omega)
    · exact z _ (by omega) (by omega)
    exact g.same _ (by omega)
  have d := (q.keep 1 (by decide)).trans h.size
  have ar := o.trans h.arena.first
  let w := endAt v prepare
  have f : Quiet v w := by
    simp only [w,prepare,endAt,Word.eval,jumped]
    repeat' apply Quiet.set (ok:=by decide)
    exact Quiet.self _
  let y := after sc w [.get 54 54,.get 55 55]
  have e : Quiet x y := ((q.trans f).set _ (i:=54) (by decide)).set _ (i:=55) (by decide)
  have lo := h.geo wide
  have out : y.index 73=output u.n R := by
    change v.index 36+v.index 1*48=_
    rw [d,ar];unfold output;omega
  have sub : a.shelf.axes⊆List.range (physical u.n) :=
    fun _ m=>List.mem_range.mpr (h.bound _ m)
  have size := ParityDefect.subset_bound h.clear sub
  rw [List.length_range] at size
  refine ⟨y,((r.seq (commandsRun sc u v prepare rfl)).seq
    (straight sc u w [.get 54 54,.get 55 55])).mono ?_,e,
    ⟨by omega,board.copy (fun i l _=>e.keep i (by unfold base at l;omega)),size,?_,
      Nat.le_of_eq out.symm,?_⟩,out,out,?_⟩
  · change 120*physical u.n+36+1+(1+(v.index 1*35+2+(1+(v.index 1*51+2+
      (1+(1+(v.index 1*371+2+(1+(1+(v.index 1*419+2+(1+0)))))))))))+2≤_
    rw [d];omega
  · intro i m
    exact (e.keep _ (by unfold bank;omega)).trans (h.words i m)
  · change v.index 36+v.index 1*32=_
    rw [ar,d];unfold base;omega
  have first : w.index 54=tail u.n R true true-1 := by
    change v.index 36+v.index 1*368-1=_
    rw [ar,d,topT,Nat.mul_comm _ 368]
  have second : w.index 55=tail u.n R true false-1 := by
    change v.index 36+v.index 1*416-1=_
    rw [ar,d,topF,Nat.mul_comm _ 416]
  intro row
  refine (getHigh sc u w first second (by omega) row).trans ((q.trans f).keep _ ?_)
  cases row
  · rw [topF];omega
  rw [topT];omega

#print axioms setupRun
end PortStrips
