import PortLaunchCapture

/-! A decoder round at an arbitrary live pair and the terminating
sentinel.  The elapsed-time marker is sampled only on occupied pairs.
-/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
  PortController ParityPrice
open TensorBlocks (Table)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {t : Table} {x y : Ctrl F P} {w : Counters P} {j : Nat}

set_option maxHeartbeats 1500000

def twiceAtom := Atom.addW (.reg 0) (.reg 0) (.reg 0)
def spin : List Atom := [.inc 17,.inc 18,.inc 18,.inc 18,.inc 18,
    .inc 19,.inc 19,.inc 19,.inc 19,twiceAtom,twiceAtom,twiceAtom,twiceAtom,twiceAtom]
def pick := sameW 2 0 (block holes) hit
def close := block [.lit 21 1]
def turn := block inspect ;;ₚ sameW 2 1 close (pick ;;ₚ block spin)
def walk := loop (.le 20 21) turn

theorem Cursor.spin (a : Cursor t D j x) (b : Shown w x) :
    let y := after D.sc x PortLaunch.spin
    Cursor t D (j+1) y ∧ Shown w y := by
  dsimp only
  refine ⟨⟨(afterLow _ _ _ (by decide : PortLaunch.spin.all lowAtom = true)).fresh a.fresh,
      a.length,congrArg Nat.succ a.label,?_,?_,a.one,a.notDone,?_,a.zero⟩,
      ⟨b.rows,b.holes,b.line,b.top,b.mate,b.main,b.aux⟩⟩
  · change x.index 18+4=_
    rw [a.first];omega
  · change x.index 19+4=_
    rw [a.second];omega
  change times32 (x.value 0) = _
  rw [a.place,nextTag]

theorem Cursor.running (a : Cursor t D j x) : ¬ test x (.le 20 21) := by
  rw [test,a.one,a.notDone];decide

structure Scan (t : Table) (D : Job F P) (j : Nat) (x : Ctrl F P) : Prop where
  atHead : Cursor t D j x
  data : ∃ w, Counts D j w ∧ Shown w x

structure Ended (t : Table) (D : Job F P) (x : Ctrl F P) : Prop where
  fresh : Fresh t D x
  n : x.index 10 = D.u.n
  m : x.index 12 = D.u.m
  c : x.index 13 = ParityPriceDigits.count D.u + 1
  l : x.index 14 = D.d.line
  a : x.index 15 = tLine D
  b : x.index 16 = mLine D
  total : x.index 17 = grand D.u
  main : x.value 3 = -(stamp D).main
  aux : x.value 4 = -(stamp D).aux

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Cursor.pick (a : Cursor t D j x) (b : Shown w x)
    (m : x.value 2 = mass D.u x j) (c : Counts D j w) (h : j < grand D.u) :
    ∃ y, Runs D.sc D.u PortLaunch.pick x y 13 ∧ Cursor t D j y ∧
      ∃ r, Counts D (j+1) r ∧ Shown r y := by
  have key : x.value 2 ≠ x.value 0 ↔ 2*j ∈ B D := by
    rw [a.place,m,←decode a.fresh.signed h,occupied,decide_eq_true_eq]
  by_cases e : x.value 2 = x.value 0
  · exact ⟨_,(eqW e (straight _ _ _ holes) _).mono (by decide),(a.hole b).1,_,
      c.hole h (fun hit => key.mpr hit e),(a.hole b).2⟩
  obtain ⟨z,r,cur,rest⟩ := a.hit b m c h (key.mp e)
  exact ⟨_,neW e r _,cur,rest⟩

theorem Scan.next (a : Scan t D j x) (h : j < grand D.u) :
    ∃ z, Runs D.sc D.u turn x z 31 ∧ Scan t D (j+1) z := by
  obtain ⟨w,c,b⟩ := a.data
  obtain ⟨cur,v,p⟩ := a.atHead.inspect b
  have nz : (after D.sc x inspect).value 2 ≠ (after D.sc x inspect).value 1 := by
    rw [p,cur.zero]
    exact nonzero cur.fresh.signed h
  obtain ⟨z,r,k,w',c',b'⟩ := cur.pick v p c h
  obtain ⟨q,data⟩ := k.spin b'
  exact ⟨_,(straight _ _ _ inspect).seq
    (neW nz (r.seq (straight _ _ _ spin)) _),q,_,c',data⟩

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Scan.done (a : Scan t D (grand D.u) x) :
    ∃ z, Runs D.sc D.u walk x z 7 ∧ Ended t D z := by
  obtain ⟨w,c,b⟩ := a.data
  obtain ⟨cur,v,p⟩ := a.atHead.inspect b
  have zero : (after D.sc x inspect).value 2 = (after D.sc x inspect).value 1 := by
    rw [p,cur.zero]; exact sentinel cur.fresh.signed
  let y := after D.sc x inspect
  let z := setI y 21 1
  have stop : test z (.le 20 21) := by
    change y.index 20 ≤ 1
    exact Nat.le_of_eq cur.one
  have r : Runs D.sc D.u turn x z 4 := (straight _ _ _ inspect).seq
    (eqW zero (straight _ _ _ [.lit 21 1]) _)
  obtain ⟨m,count,line,top,mate,time⟩ := c.finish
  exact ⟨z,Runs.again a.atHead.running r (Runs.stop _ _ stop _),
    ⟨((Still.refl y).set (k:=21) (by decide) (by decide) 1).fresh cur.fresh,
      cur.length,v.rows.trans m,v.holes.trans count,v.line.trans line,
      v.top.trans top,v.mate.trans mate,cur.label,
      v.main.trans (congrArg Lex.main time),v.aux.trans (congrArg Lex.aux time)⟩⟩

theorem Scan.run (a : Scan t D j x) (r : Nat) (eq : j+r=grand D.u) :
    ∃ z, Runs D.sc D.u walk x z (33*r+7) ∧ Ended t D z := by
  induction r generalizing x j with
  | zero =>
    rw [Nat.add_zero] at eq
    subst j;exact a.done
  | succ r ih =>
    obtain ⟨y,se,b⟩ := a.next (by omega)
    obtain ⟨z,s,e⟩ := ih b (by omega)
    exact ⟨_,(Runs.again a.atHead.running se s).mono (by omega),e⟩

#print axioms Cursor.spin
#print axioms Cursor.running
#print axioms Cursor.pick
#print axioms Scan.next
#print axioms Scan.done
#print axioms Scan.run

end PortLaunch
