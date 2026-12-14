import PortChartSignedGuard

/-! Literal guarded loop. The rejected head incurs its ordinary probe-free
overhead only; its suffix is certified late, not traversed. -/
namespace PortChart.Cutoff
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex)
open PortDeadlineTree (Entry)
open PortDeadlineModel (HeapLayout)
open PortLaneScene (Config State budget)
open PortLaneSceneDeadline (Guard Saved)
open PortLaneScanRun (Answer)
open PortChart.PriceBank (read regs ptrs lex)
open FiveStore (Store)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {t : Table} {u : Input F P} {sc : Scalars P}
  {s : Store F} {N w D d L : Nat} {l : HeapLayout d}
  {o x y z : Ctrl F P} {a : Config t u s N w D l o}
  {p : Option (Lex P)}

variable {es : List (Packet P)} {e : Packet P}

def walk (t : Table) (enabled : Bool) : Cmd :=
  PortChart.loop (.le 104 103) (step t enabled)
def program (t : Table) (enabled : Bool) : Cmd :=
  block PortLaneScanRun.initialise ;;ₚ walk t enabled

abbrev Chain (es : List (Packet P)) := es.Pairwise (fun a b=>headTime a≤headTime b)
def Done (s : Store F) (es : List (Packet P)) (y : Ctrl F P) :=
  y.index 103=(Answer.find (hit s) es).flag ∧
  ∀e,Answer.find (hit s) es=.hit e → Label s e y

theorem quiet (pre : Guard a L es x) (hi : 128≤L) (hr : 18≤a.low)
    (old : Preloaded o p) (silent : ∀ e rest,es=e::rest → ¬before p (headTime e)) :
    ∃y,Runs sc u (walk t p.isSome) x y ((budget a+20)*Answer.visits (hit s) ([] : List (Packet P)) +1) ∧
      Ready a y L ∧ Done s [] y := by
  have go : ¬test x (.le 104 103) := by simp [test,pre.1.flag,pre.1.stop]
  obtain ⟨y,run,one,last,ready⟩:=endStep (sc:=sc) pre hi hr old silent
  have stop : test y (.le 104 103) := by simp [test,one,last]
  refine ⟨y,(Runs.again go run (Runs.stop _ _ stop _)).mono ?_,ready,one,?_⟩
  · simp [Answer.visits]
  intro e bad;cases bad

theorem checked (pre : Guard a L es x) (hi : 128≤L) (hr : 18≤a.low)
    (old : Preloaded o p) (sorted : Chain es) :
    ∃y,Runs sc u (walk t p.isSome) x y ((budget a+20)*Answer.visits (hit s) (trim p es)+1) ∧
      Ready a y L ∧ Done s (trim p es) y := by
  induction es generalizing x with
  | nil => exact quiet pre hi hr old (fun _ _ bad=>by cases bad)
  | cons e es ih =>
    by_cases live : before p (headTime e)
    · have keep : trim p (e::es) = e::trim p es := by
        unfold trim;rw [List.filter_cons,ite_eq_left live]
      rw [keep]
      obtain ⟨z,first,miss,yes⟩:=enterStep (sc:=sc) pre hi hr old live
      have go : ¬test x (.le 104 103) := by simp [test,pre.1.flag,pre.1.stop]
      by_cases off : hit s e=0
      · obtain ⟨y,more,ready,tag,label⟩:=ih (miss off) sorted.tail
        refine ⟨y,(Runs.again go first more).mono ?_,ready,?_⟩
        · simp only [Answer.visits,off,ite_true,Nat.mul_add,Nat.mul_one]; omega
        simpa only [Done,Answer.find,off,ite_true] using And.intro tag label
      obtain ⟨two,last,ready,label⟩:=yes off
      have stop : test z (.le 104 103):=by simp [test,two,last]
      refine ⟨z,(Runs.again go first (Runs.stop _ _ stop _)).mono ?_,ready,?_⟩
      · simp [Answer.visits,off] <;> omega
      simp only [Done,Answer.find,off,ite_false,Answer.flag]
      exact ⟨two,fun i same=>by cases same; exact label⟩
    · have done : trim p (e::es)=[] := afterEnd headTime p sorted live
      rw [done]
      exact quiet pre hi hr old (by intro i r same;cases same;exact live)

theorem run (h : PortLaneSceneStart.Warm a es x) (hi : 128≤L) (hr : 18≤a.low)
    (space : x.index 60+4*a.levels*es.length≤L) (keep : Saved L a.scratch o x)
    (old : Preloaded o p) (sorted : Chain es) :
    ∃y,Runs sc u (program t p.isSome) x y ((budget a+20)*Answer.visits (hit s) (trim p es)+3) ∧
      Ready a y L ∧ Done s (trim p es) y := by
  have sg : Guard a L es (after sc x PortLaneScanRun.initialise) := by
    refine ⟨PortLaneSceneStart.ready (sc:=sc) h,?_,?_⟩
    · rw [PortLaneScanRun.initFrame 60 (by decide) (by decide)];exact space
    intro i lo hi'
    have same := PortLaneScanRun.initFrame (sc:=sc) (x:=x) i
      (by unfold PortLaneScanRun.flag;omega) (by unfold PortLaneScanRun.stopFlag;omega)
    exact ⟨same.trans (keep i lo hi').1,(keep i lo hi').2⟩
  obtain ⟨y,walk,ready,done⟩:=checked (sc:=sc) sg hi hr old sorted
  have start : Runs sc u (block PortLaneScanRun.initialise) x
      (after sc x PortLaneScanRun.initialise) 2 := straight _ _ _ _
  exact ⟨y,(start.seq walk).mono (by omega),ready,done⟩

#print axioms quiet
#print axioms checked
#print axioms run
end PortChart.Cutoff
