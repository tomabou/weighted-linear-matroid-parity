import PortLaunchCursor

/-! A repeated mark replaces the timestamp sample; the first mark,
and only that one, latches the ordinary winning index. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
  PortController ParityPrice
open TensorBlocks (Table)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {t : Table} {x y : Ctrl F P} {w : Counters P} {j : Nat}

set_option maxHeartbeats 2000000

def choose := fork (.le 12 20) (block [.mov 14 17]) skip
def writeHit : List Atom := [.inc 12,.dec 18,.dec 19,
    .addW (.reg 3) (.ptr 18) (.ptr 19),.half (.reg 3) (.reg 3),
    .half (.reg 4) (.reg 2),.inc 18,.inc 19]
def hit := choose ;;ₚ block writeHit

theorem Cursor.choose (a : Cursor t D j x) (b : Shown w x)
    (m : x.value 2 = mass D.u x j) :
    ∃ y, Runs D.sc D.u PortLaunch.choose x y 2 ∧ Cursor t D j y ∧
      Shown {w with line := if w.rows ≤ 1 then j else w.line} y ∧
      y.value 2 = mass D.u y j := by
  by_cases h : w.rows ≤ 1
  · rw [ite_eq_left h]
    have r := straight D.sc D.u x [.mov 14 17]
    refine ⟨_,Runs.yes (d:=.le 12 20) (by rw [test,b.rows,a.one];exact h) r _,
      ⟨(afterLow _ _ _ (by decide : [.mov 14 17].all lowAtom = true)).fresh a.fresh,
      a.length,a.label,a.first,a.second,a.one,a.notDone,a.place,a.zero⟩,
      ⟨b.rows,b.holes,a.label,b.top,b.mate,b.main,b.aux⟩,m⟩
  rw [ite_eq_right h]
  exact ⟨_,Runs.no (d:=.le 12 20) (by rw [test,b.rows,a.one];exact h)
    (Runs.skip _ _ _) _,a,b,m⟩

theorem Cursor.write (a : Cursor t D j x) (b : Shown w x)
    (m : x.value 2 = mass D.u x j) :
    let y := after D.sc x writeHit
    Cursor t D j y ∧ Shown
      {w with rows := w.rows+1, time := ParityPrice.half D.sc (read D.u x (2*j) + read D.u x (2*j+1))} y := by
  dsimp only
  refine ⟨⟨(afterLow _ _ _ (by decide : writeHit.all lowAtom = true)).fresh a.fresh,
      a.length,a.label,?_,?_,a.one,a.notDone,a.place,a.zero⟩,
      ⟨congrArg Nat.succ b.rows,b.holes,b.line,b.top,b.mate,?_,?_⟩⟩
  · change x.index 18-1+1=_
    rw [a.first];omega
  · change x.index 19-1+1=_
    rw [a.second];omega
  · change D.sc.half (x.value (x.index 18-1) + x.value (x.index 19-1)) =
      D.sc.half (x.value (16+64*D.u.n+2*(2*j))+x.value (16+64*D.u.n+2*(2*j+1)))
    rw [a.first,a.second,Nat.add_sub_cancel,Nat.add_sub_cancel]
  · exact congrArg D.sc.half m

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
omit [LT P] [Std.LawfulOrderLT P] in
theorem Cursor.hit (a : Cursor t D j x) (b : Shown w x)
    (m : x.value 2 = mass D.u x j) (c : Counts D j w) (h : j < grand D.u)
    (occupied : 2*j ∈ B D) :
    ∃ y, Runs D.sc D.u PortLaunch.hit x y 10 ∧ Cursor t D j y ∧
      ∃ r, Counts D (j+1) r ∧ Shown r y := by
  obtain ⟨z,k,a',b',m'⟩ := a.choose b m
  obtain ⟨ca,data⟩ := a'.write b' m'
  exact ⟨_,k.seq (straight _ _ _ writeHit),ca,_,c.hit a'.fresh.signed h occupied,data⟩

#print axioms Cursor.choose
#print axioms Cursor.write
#print axioms Cursor.hit

end PortLaunch
