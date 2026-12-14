import StencilCode
import StencilModel

/-! Sparse-role retirement, primitive step.  A slot is pulled into a rank
vector precisely when its owner matches the retiring label.  Equality of
index words uses two ordered tests; resetting missing slots encoded by
(self, zero) is harmless.  No scalar equality test is needed. -/
namespace StencilCut
open Lean.Grind StencilCode StencilModel ParityMachine
open RollCode (Tape setI setF)
open FiveStore (Sparse clear takeCoeff)

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {d i : Nat} {m : Sparse F}

omit [Field F] [DecidableEq F] in
theorem src_clear (m : Sparse F) (d i : Nat) :
    src (clear m d) i = if src m i=d then i else src m i := by
  unfold src clear
  cases e : m i with
  | none => simp
  | some p => obtain ⟨a,b⟩ := p; by_cases h : a=d <;> simp [h]

omit [DecidableEq F] in
theorem wt_clear (m : Sparse F) (d i : Nat) :
    wt (clear m d) i = if src m i=d then 0 else wt m i := by
  unfold wt src clear
  cases e : m i with
  | none => simp
  | some p => obtain ⟨a,b⟩ := p; by_cases h : a=d <;> simp [h]

omit [DecidableEq F] in
theorem coeff (m : Sparse F) (d i : Nat) :
    takeCoeff m d i = if src m i=d then wt m i else 0 := by
  unfold takeCoeff wt src
  cases e : m i with
  | none => simp
  | some p => obtain ⟨a,b⟩ := p; simp

def init : List Atom := [.set 17 0,.set 16 1,.store 15 17]
def cancel : List Atom := [.mov 10 11,.set 16 0]
def clearOne : List Atom := [.set 16 0,.store 15 12,.store 12 17,.save 13 14]
def cmp := (block init ;;ₜ .loop 10 11 (block cancel)) ;;ₜ .loop 11 10 (block cancel)
def cmd := cmp ;;ₜ .loop 17 16 (block clearOne)
def Fixed (k : Nat) := k≠10 ∧ k≠16 ∧ k≠17

structure Checked (x y : Tape F) : Prop where
  zero : y.ix 17=0
  flag : y.ix 16=if x.ix 10=x.ix 11 then 1 else 0
  fixed : ∀ k, Fixed k → y.ix k=x.ix k
  vacant : y.mem (x.ix 15)=0
  keep : ∀ k, k≠x.ix 15 → y.mem k=x.mem k

theorem compare (z : x.mem 0=0) : ∃ y, Runs cmp x y 13 ∧ Checked x y := by
  let a := after x init
  let b := after a cancel
  have l : a.ix 10=x.ix 10 := rfl
  have r : a.ix 11=x.ix 11 := rfl
  have stop : b.ix 10=b.ix 11 := rfl
  have e : Runs (block init) x a 3 := straight x _
  have f : Eval (block cancel) a b 2 := by
    exact .seq (.atom _ _) (.seq (.atom _ _) (.skip _))
  have missed (ne : x.ix 10≠x.ix 11) : Checked x b := by
    refine ⟨rfl,by rw [ite_eq_right ne];rfl,?_,?_,?_⟩
    · intro k h
      simp only [a,b,init,cancel,after,act,setI,setF,put,h.1,h.2.1,h.2.2,ite_false]
    · simp [a,b,init,cancel,after,act,setI,setF,put,z];grind
    intro k h
    simp [a,b,init,cancel,after,act,setI,setF,put,h]
  obtain ⟨i,g,c⟩ := e
  by_cases eq : x.ix 10=x.ix 11
  · refine ⟨a,⟨_,(g.seq (.stop (by omega))).seq (.stop (by omega)),by omega⟩,
      rfl,by rw [ite_eq_left eq];rfl,?_,?_,?_⟩
    · intro k h
      simp only [a,init,after,act,setI,setF,put,h.2.1,h.2.2,ite_false]
    · simp [a,init,after,act,setI,setF,put,z];grind
    intro k h
    simp [a,init,after,act,setI,setF,put,h]
  by_cases lt : x.ix 10<x.ix 11
  · exact ⟨b,⟨_,(g.seq (.again (by omega) f (.stop (by omega)))).seq (.stop (by omega)),
      by omega⟩,missed eq⟩
  exact ⟨b,⟨_,(g.seq (.stop (by omega))).seq (.again (by omega) f (.stop (by omega))),
    by omega⟩,missed eq⟩

structure Result (x y : Tape F) : Prop where
  zero : y.mem 0=0
  dst : y.mem (x.ix 15)=if x.ix 10=x.ix 11 then x.mem (x.ix 12) else 0
  weight : y.mem (x.ix 12)=if x.ix 10=x.ix 11 then 0 else x.mem (x.ix 12)
  owner : y.ix (x.ix 13)=if x.ix 10=x.ix 11 then x.ix 14 else x.ix (x.ix 13)
  fixed : ∀ k, Fixed k → k≠x.ix 13 → y.ix k=x.ix k
  stable : ∀ k, k≠x.ix 15 → k≠x.ix 12 → y.mem k=x.mem k

theorem run (zero : x.mem 0=0) (own : 22≤x.ix 13)
    (lo : 0<x.ix 12) (room : x.ix 12<x.ix 15) :
    ∃ y, Runs cmd x y 20 ∧ Result x y := by
  obtain ⟨a,⟨i,g,c⟩,r⟩ := compare zero
  have z := r.zero
  have v := r.flag
  have zf : a.mem 0=0 := (r.keep 0 (by omega)).trans zero
  have af := r.fixed 12 (by unfold Fixed;decide)
  have ap := r.fixed 13 (by unfold Fixed;decide)
  have ao := r.fixed 14 (by unfold Fixed;decide)
  have ad := r.fixed 15 (by unfold Fixed;decide)
  have wt : a.mem (x.ix 12)=x.mem (x.ix 12) := r.keep _ (by omega)
  by_cases eq : x.ix 10=x.ix 11
  · rw [ite_eq_left eq] at v
    let b := after a clearOne
    have f : Eval (block clearOne) a b 4 :=
      .seq (.atom _ _) (.seq (.atom _ _) (.seq (.atom _ _) (.seq (.atom _ _) (.skip _))))
    have stop : b.ix 16≤b.ix 17 := by
      simp only [b,clearOne,after,act,setI,setF,put,Nat.reduceEqDiff,ite_true,ite_false,ap,
        show 16≠x.ix 13 by omega,show 17≠x.ix 13 by omega]
      omega
    refine ⟨b,⟨_,g.seq (.again (by omega) f (.stop stop)),by omega⟩,?_,?_,?_,?_,?_,?_⟩
    · simp [b,clearOne,after,act,setI,setF,put,af,ad,zf,show 0≠x.ix 12 by omega,
        show 0≠x.ix 15 by omega]
    · simp [b,clearOne,after,act,setI,setF,put,af,ad,zf,wt,eq,show x.ix 15≠x.ix 12 by omega];grind
    · simp [b,clearOne,after,act,setI,setF,put,af,ad,z,zf,eq,show 0≠x.ix 15 by omega];grind
    · simp [b,clearOne,after,act,setI,setF,put,ap,ao,eq]
    · intro k h ne
      simp [b,clearOne,after,act,setI,setF,put,ap,h.2.1,ne,r.fixed _ h]
    intro k n1 n2
    simp [b,clearOne,after,act,setI,setF,put,af,ad,n1,n2,r.keep _ n1]
  rw [ite_eq_right eq] at v
  exact ⟨a,⟨_,g.seq (.stop (by omega)),by omega⟩,zf,by rw [ite_eq_right eq];exact r.vacant,
    by rw [ite_eq_right eq];exact wt,by rw [ite_eq_right eq];exact r.fixed _ (by unfold Fixed;omega),
    fun _ h _ => r.fixed _ h,fun _ h _ => r.keep _ h⟩

#print axioms src_clear
#print axioms run
end StencilCut
