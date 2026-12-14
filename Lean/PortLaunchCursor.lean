import PortLaunchLow

/-! The executable read head. The row and column counters are
independent of overwritten scratch state and of the signed archive. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
  PortController ParityPrice
open TensorBlocks (Table)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {t : Table} {x y : Ctrl F P} {w : Counters P} {j : Nat}

set_option maxHeartbeats 1800000

structure Cursor (t : Table) (D : Job F P) (i : Nat) (x : Ctrl F P) : Prop where
  fresh : Fresh t D x
  length : x.index 10 = D.u.n
  label : x.index 17 = i
  first : x.index 18 = 16+64*D.u.n+2*(2*i)+1
  second : x.index 19 = 16+64*D.u.n+2*(2*i+1)+1
  one : x.index 20 = 1
  notDone : x.index 21 = 0
  place : x.value 0 = tag D.sc i
  zero : x.value 1 = 0

structure Shown (w : Counters P) (x : Ctrl F P) : Prop where
  rows : x.index 12 = w.rows
  holes : x.index 13 = w.holes
  line : x.index 14 = w.line
  top : x.index 15 = w.top
  mate : x.index 16 = w.mate
  main : x.value 3 = w.time.main
  aux : x.value 4 = w.time.aux

def firstOps : List Atom :=
  [.lit 12 1,.lit 13 0,.lit 14 0,.lit 15 0,.lit 16 0,.lit 17 0,.lit 20 1,.lit 21 0,
   .mov 19 18,.inc 19,.inc 19,.subW (.reg 1) (.reg 0) (.reg 0)]

def prepare (t : Table) := block seed ;;ₚ readCols t ;;ₚ
  block [.lit 18 17] ;;ₚ advance 18 11 ;;ₚ one (.unitW (.reg 0)) ;;ₚ block firstOps

theorem prepared (h : Fresh t D x) :
    ∃ y, Runs D.sc D.u (prepare t) x y (517*D.u.n+20) ∧
      Cursor t D 0 y ∧ ∃ w, Counts D 0 w ∧ Shown w y := by
  obtain ⟨z,r,m⟩ := colsRun D.sc D.u h.live.dim (startMeter D.sc x)
  have s := straight D.sc D.u z [.lit 18 17]
  let a := setI z 18 17
  have f := advanceRun (i:=18) (j:=11) D.sc D.u a (by decide) (by decide) (by decide)
  rw [show a.index 11=64*D.u.n from m.wide] at f
  let b := raised a 18 (64*D.u.n)
  let c := setV b 0 D.sc.unitW
  have g : Runs D.sc D.u (one (.unitW (.reg 0))) b c 1 := by apply Runs.op; intro; rfl
  let d := after D.sc c firstOps
  have stay : Low x d :=
    (((m.same.set (k:=18) (by decide) (by decide) 17).set
      (k:=18) (by decide) (by decide) (a.index 18+64*D.u.n)).set
      (k:=26) (by decide) (by decide) (64*D.u.n)).low.trans
        (Low.price b (k:=0) (by decide) D.sc.unitW) |>.trans
          (afterLow D.sc c firstOps (by decide))
  refine ⟨d,((straight _ _ _ seed).seq (r.seq
      (s.seq (f.seq (g.seq (straight _ _ _ firstOps)))))).mono ?_,
      ⟨stay.fresh h,m.cols,rfl,?_,?_,rfl,rfl,?_,?_⟩,_,beginCount _ ⟨d.value 3,d.value 4⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · change 3+(D.u.n*261+1+(1+(4*(64*D.u.n)+2+(1+12)))) ≤ _
    omega
  · change 17+64*D.u.n=_
    omega
  · change 17+64*D.u.n+1+1=_
    omega
  · change D.sc.unitW = _
    rw [tag,Int.pow_zero,IntModule.one_zsmul]
  · change D.sc.unitW-D.sc.unitW=0
    grind

def inspect : List Atom := [.addW (.reg 2) (.ptr 18) (.ptr 19)]
def holes : List Atom := [.inc 13,.mov 16 15,.mov 15 17]

theorem Cursor.inspect (a : Cursor t D j x) (b : Shown w x) :
    let y := after D.sc x PortLaunch.inspect
    Cursor t D j y ∧ Shown w y ∧ y.value 2 = mass D.u y j := by
  dsimp only
  refine ⟨⟨(afterLow _ _ _ (by decide : PortLaunch.inspect.all lowAtom = true)).fresh a.fresh,
      a.length,a.label,a.first,a.second,a.one,a.notDone,a.place,a.zero⟩,
      ⟨b.rows,b.holes,b.line,b.top,b.mate,b.main,b.aux⟩,?_⟩
  change x.value (x.index 18)+x.value (x.index 19) = _
  rw [a.first,a.second]
  simp only [mass,read,PortLaunch.inspect,after,act,setV,put,Adr.atReg,ite_eq_right
    (show 16+64*D.u.n+2*(2*j)+1≠2 by omega),ite_eq_right
    (show 16+64*D.u.n+2*(2*j+1)+1≠2 by omega)]

theorem Cursor.hole (a : Cursor t D j x) (b : Shown w x) :
    let y := after D.sc x holes
    Cursor t D j y ∧ Shown (w.hole j) y :=
  ⟨⟨(afterLow _ _ _ (by decide : holes.all lowAtom = true)).fresh a.fresh,
     a.length,a.label,a.first,a.second,a.one,a.notDone,a.place,a.zero⟩,
   ⟨b.rows,congrArg Nat.succ b.holes,b.line,a.label,b.top,b.main,b.aux⟩⟩

#print axioms prepared
#print axioms Cursor.inspect
#print axioms Cursor.hole

end PortLaunch
