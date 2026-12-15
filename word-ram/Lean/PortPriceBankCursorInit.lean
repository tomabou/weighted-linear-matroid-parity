import PortPriceBankCursor
namespace PortChart.PriceBank
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine
open ParityPriceDigits (count)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Ctrl F P} (D : Job F P)

structure WalkStart (x y : Ctrl F P) : Prop where
  fixed : Fixed x y
  j : y.index 51=0
  src : y.index 52=16
  src' : y.index 53=17
  dst : Slots y D.bank
  g : y.index 60=D.coef
  kind : y.index 61=D.coef
  flip : y.index 64=2

theorem initRun (h : MapRegs D x) :
    ∃ y, Runs D.sc D.u walkCmd x y 13 ∧ WalkStart D x y := by
  let a := after D.sc x walkHead
  let b := after D.sc a walkSlots
  let c := after D.sc b walkTail
  have ia (i : Nat) (l : i≠51) (m : i≠52) (n : i≠53) : a.index i=x.index i := by
    simp [a,walkHead,after,act,setI,put,l,m,n]
  have ib (i : Nat) (l : i≠54) (m : i≠55) (n : i≠56) (p : i≠57) :
      b.index i=a.index i := by simp [b,walkSlots,after,act,setI,put,l,m,n,p]
  have ic (i : Nat) (l : i≠60) (m : i≠61) (n : i≠64) : c.index i=b.index i := by
    simp [c,walkTail,after,act,setI,put,l,m,n]
  have old : a.index 46=D.bank := (ia 46 (by decide) (by decide) (by decide)).trans h.bank
  have old' : b.index 40=D.coef :=
    (ib 40 (by decide) (by decide) (by decide) (by decide)).trans
      ((ia 40 (by decide) (by decide) (by decide)).trans h.coef)
  have keep (i : Nat) (hi : i<51 ∨ 100≤i) : c.index i=x.index i :=
    (ic i (by omega) (by omega) (by omega)).trans
      ((ib i (by omega) (by omega) (by omega) (by omega)).trans
        (ia i (by omega) (by omega) (by omega)))
  have fixed : Fixed x c := ⟨keep,rfl,rfl,rfl⟩
  refine ⟨c,(straight D.sc D.u x walkHead).seq
   ((straight D.sc D.u a walkSlots).seq (straight D.sc D.u b walkTail)),fixed,
   ?_,?_,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [ic 51 (by decide) (by decide) (by decide),ib 51 (by decide) (by decide) (by decide) (by decide)]
    rfl
  · rw [ic 52 (by decide) (by decide) (by decide),ib 52 (by decide) (by decide) (by decide) (by decide)]
    rfl
  · rw [ic 53 (by decide) (by decide) (by decide),ib 53 (by decide) (by decide) (by decide) (by decide)]
    rfl
  · rw [ic 54 (by decide) (by decide) (by decide)]
    change a.index 46=_
    exact old
  · rw [ic 55 (by decide) (by decide) (by decide)]
    change a.index 46+1=_
    rw [old]
  · rw [ic 56 (by decide) (by decide) (by decide)]
    change a.index 46+1+1=_
    rw [old] <;> omega
  · rw [ic 57 (by decide) (by decide) (by decide)]
    change a.index 46+1+1+1=_
    rw [old] <;> omega
  · exact old'
  · exact old'
  · rfl

theorem beginRun (h : MapRegs D x) :
    ∃ y, Runs D.sc D.u beginWalk x y (4*count D.u+15) ∧ Cursor D y 0 0 ∧ Fixed x y := by
  obtain ⟨a,r,w⟩ := initRun D h
  let y := added a 61 (count D.u)
  have count' : a.index 4=count D.u := (w.fixed.i _ (.inl (by decide))).trans h.seed.2.2.2.1
  have e := incRun D.sc D.u a (i:=61) (j:=4) (by decide) (by decide) (by decide)
  rw [count'] at e
  have stay (i : Nat) (ne : i≠61) (ne' : i≠99) : y.index i=a.index i := by
    simp only [y,added,key,ite_eq_right ne,ite_eq_right ne']
  have flag : y.index 61=D.coef+count D.u := by
    simp [y,added,key,w.kind]
  refine ⟨y,(r.seq e).mono (by omega),⟨?_,?_,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩,
    w.fixed.trans ⟨fun i hi => stay i (by omega) (by omega),rfl,rfl,rfl⟩⟩
  · rw [stay _ (by decide) (by decide),w.j]
  · exact (stay _ (by decide) (by decide)).trans w.src
  · exact (stay _ (by decide) (by decide)).trans w.src'
  · simpa using (stay 54 (by decide) (by decide)).trans w.dst.a0
  · simpa using (stay 55 (by decide) (by decide)).trans w.dst.a1
  · simpa using (stay 56 (by decide) (by decide)).trans w.dst.b0
  · simpa using (stay 57 (by decide) (by decide)).trans w.dst.b1
  · simpa using (stay 60 (by decide) (by decide)).trans w.g
  · simpa using flag
  · exact (stay _ (by decide) (by decide)).trans w.flip

#print axioms initRun
#print axioms beginRun
end PortChart.PriceBank
