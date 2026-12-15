import PortPriceBankCore

/-! Compute the exact first augmentation time in both price coordinates
using the three actual old price slots selected by the live winner. -/
namespace PortChart.PriceBank
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine
open ParityPrice (Lex)

def lane (dst tmp a b c : Nat) : List Atom :=
  [.subW (.reg dst) (.ptr a) (.ptr b),.subW (.reg tmp) (.ptr a) (.ptr c),
   .addW (.reg dst) (.reg dst) (.reg tmp),.half (.reg dst) (.reg dst)]
def zeros : List Atom := sub (regs 4) (regs 0) (regs 0)
def clockCmd := block (lane 0 2 66 68 70) ;;ₚ block (lane 1 3 67 69 71) ;;ₚ block zeros

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Ctrl F P} (D : Job F P)

structure Addressed (x : Ctrl F P) : Prop where
  v : x.value=D.x.value
  j : x.index 66=slot D.d.line
  j' : x.index 67=slot D.d.line+1
  a : x.index 68=slot (ParityPriceDigits.count D.u+D.d.top)
  a' : x.index 69=slot (ParityPriceDigits.count D.u+D.d.top)+1
  b : x.index 70=slot (ParityPriceDigits.count D.u+D.d.mate)
  b' : x.index 71=slot (ParityPriceDigits.count D.u+D.d.mate)+1

omit [DecidableEq F] [DecidableLE P] in
theorem after_append (sc : Scalars P) (x : Ctrl F P) (as bs : List Atom) :
    after sc x (as++bs)=after sc (after sc x as) bs := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => exact ih _

structure Lane (x y : Ctrl F P) (dst tmp : Nat) (v : P) : Prop where
  answer : y.value dst=v
  index : y.index=x.index
  field : y.field=x.field
  res : y.result=x.result
  keep : ∀ i, i≠dst → i≠tmp → y.value i=x.value i

omit [DecidableEq F] [DecidableLE P] in
theorem lane_eval (sc : Scalars P) (x : Ctrl F P) {dst tmp a b c : Nat}
    (sep : dst≠tmp) (lo : dst<16)
    (h₁ : 16≤x.index a) (h₃ : 16≤x.index c) :
    Lane x (after sc x (lane dst tmp a b c)) dst tmp
      (sc.half ((x.value (x.index a)-x.value (x.index b))+
        (x.value (x.index a)-x.value (x.index c)))) := by
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · simp only [lane,after,act,setV,put,Adr.atReg,ite_true,ite_eq_right sep,
      ite_eq_right (show x.index a≠dst by omega),ite_eq_right (show x.index c≠dst by omega)]
  · intro i m n
    simp only [lane,after,act,setV,put,Adr.atReg,ite_eq_right m,ite_eq_right n]

theorem lane_run (sc : Scalars P) (u : Input F P) (x : Ctrl F P) {dst tmp a b c : Nat}
    (sep : dst≠tmp) (lo : dst<16)
    (h₁ : 16≤x.index a) (h₃ : 16≤x.index c) :
    ∃ y, Runs sc u (block (lane dst tmp a b c)) x y 4 ∧ Lane x y dst tmp
      (sc.half ((x.value (x.index a)-x.value (x.index b))+
        (x.value (x.index a)-x.value (x.index c)))) :=
  ⟨_,straight sc u x _,lane_eval sc x sep lo h₁ h₃⟩

structure ClockFrame (x y : Ctrl F P) (T : Lex P) : Prop where
  value : read y (regs 0)=T
  zero : y.value 4=0
  field : y.field=x.field
  index : y.index=x.index
  result : y.result=x.result
  stable : ∀ i, 16≤i → y.value i=x.value i

structure ZeroRun (x y : Ctrl F P) : Prop where
  main : y.value 4=0
  keep : ∀ i,i≠4 → i≠5 → y.value i=x.value i
  index : y.index=x.index
  field : y.field=x.field
  res : y.result=x.result

theorem zero_run (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y, Runs sc u (block zeros) x y 2 ∧ ZeroRun x y := by
  refine ⟨_,straight sc u x _,?_,?_,rfl,rfl,rfl⟩
  · change x.value 0-x.value 0=0
    grind
  · intro i hi hj
    simp [zeros,sub,after,act,setV,put,regs,Adr.atReg,hi,hj]

theorem pair_eval (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (a0 : 16≤x.index 66) (a1 : 16≤x.index 67) (b1 : 16≤x.index 69)
    (c0 : 16≤x.index 70) (c1 : 16≤x.index 71) :
    ∃ y, Runs sc u clockCmd x y 10 ∧ ClockFrame x y
      (ParityPrice.half sc ((read x (ptrs 66 67)-read x (ptrs 68 69))+
        (read x (ptrs 66 67)-read x (ptrs 70 71)))) := by
  obtain ⟨a,g,ha⟩ := lane_run sc u x (dst:=0) (tmp:=2) (a:=66) (b:=68) (c:=70)
    (by decide) (by decide) a0 c0
  obtain ⟨b,f,hb⟩ := lane_run sc u a (dst:=1) (tmp:=3) (a:=67) (b:=69) (c:=71)
    (by decide) (by decide) (by rw [ha.index]; exact a1) (by rw [ha.index]; exact c1)
  have leg (i : Nat) (h : 16≤x.index i) : a.value (a.index i)=x.value (x.index i) := by
    rw [ha.index]; exact ha.keep _ (by omega) (by omega)
  have r0 := (hb.keep 0 (by decide) (by decide)).trans ha.answer
  have r1 := hb.answer
  rw [leg 67 a1,leg 69 b1,leg 71 c1] at r1
  obtain ⟨y,j,k⟩ := zero_run sc u b
  refine ⟨y,g.seq (f.seq j),?_,k.main,k.field.trans (hb.field.trans ha.field),
    k.index.trans (hb.index.trans ha.index),k.res.trans (hb.res.trans ha.res),?_⟩
  · apply ParityPrice.ext
    · exact (k.keep 0 (by decide) (by decide)).trans r0
    · exact (k.keep 1 (by decide) (by decide)).trans r1
  · intro i hi
    exact (k.keep i (by omega) (by omega)).trans
      ((hb.keep i (by omega) (by omega)).trans (ha.keep i (by omega) (by omega)))

theorem clockRun (h : Addressed D x) :
    ∃ y, Runs D.sc D.u clockCmd x y 10 ∧
    read y (regs 0)=clock D.sc D.u D.x D.d ∧ y.value 4=0 ∧
      y.field=x.field ∧ y.index=x.index ∧ y.result=x.result ∧
        ∀ i, 16≤i → y.value i=x.value i := by
  obtain ⟨y,r,z⟩ := pair_eval D.sc D.u x (by rw [h.j,slot];omega)
    (by rw [h.j',slot];omega) (by rw [h.a',slot];omega)
    (by rw [h.b,slot];omega) (by rw [h.b',slot];omega)
  have s (a b : Nat) (eq : x.index a=slot b) (eq' : x.index (a+1)=slot b+1) :
      read x (ptrs a (a+1))=pairPrice D.x b := by
    apply ParityPrice.ext
    · change x.value (x.index a)=_
      rw [eq,h.v];rfl
    · change x.value (x.index (a+1))=_
      rw [eq',h.v];rfl
  have e0 : read x (ptrs 66 67)=pairPrice D.x D.d.line := s _ _ h.j h.j'
  have e1 : read x (ptrs 68 69)=pairPrice D.x (ParityPriceDigits.count D.u+D.d.top) :=
    s _ _ h.a h.a'
  have e2 : read x (ptrs 70 71)=pairPrice D.x (ParityPriceDigits.count D.u+D.d.mate) :=
    s _ _ h.b h.b'
  have result := z.value
  rw [e0,e1,e2] at result
  exact ⟨y,r,result,z.zero,z.field,z.index,z.result,z.stable⟩

#print axioms clockRun
end PortChart.PriceBank
