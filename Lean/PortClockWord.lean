import PortSeedSeries

/-! Clock actuation directly from the selected heap leaf. The calendar
tag word has already chosen the correct direct/doubled rate. The machine
reads both words of that Lex value, forms the exact half in scratch 12,13,
and updates both endpoint words according to the encoded role. -/
namespace PortClockShift
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex half)
open ParityGuard (Role move)
open PortIndexPacket (price)
open PortLaunch.Records (ptr)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z w : Ctrl F P} {u : Input F P} {sc : Scalars P} {δ : Lex P}
  {B T M p i j k : Nat}

def cache (x : Ctrl F P) := x.index 101
def delta (sc : Scalars P) (x : Ctrl F P) := half sc (PortDeadlineMerge.key x (cache x))

def halve : List Atom := [.mov 10 101,.half (.reg 12) (.ptr 10),
  .inc 10,.half (.reg 13) (.ptr 10)]

theorem atHalf (sc : Scalars P) (x : Ctrl F P) (hi : 16≤cache x) :
    let y := after sc x halve
    price y 12=delta sc x ∧ (∀ i,i≠10 → y.index i=x.index i) ∧
      (∀ i,i≠12 → i≠13 → y.value i=x.value i) ∧ y.field=x.field ∧ y.result=x.result := by
  intro y
  have h : cache x+1≠12 := by omega
  refine ⟨?_,?_,?_,rfl,rfl⟩
  · change (⟨sc.half (x.value (cache x)),sc.half ((put x.value 12
      (sc.half (x.value (cache x)))) (cache x+1))⟩ : Lex P)=_
    rw [show put x.value 12 (sc.half (x.value (cache x))) (cache x+1)=x.value (cache x+1)
      from ite_eq_right h];rfl
  · intro i lo
    simp [y,halve,after,act,setI,setV,put,lo]
  intro i l a
  simp [y,halve,after,act,setI,setV,Adr.atReg,put,l,a]

def code (s : Role) := match s with
  | .plus => 1
  | .idle => 2
  | .minus => 0

def shift (s : Role) : List Atom := match s with
  | .plus => [.subW (.ptr 13) (.ptr 13) (.reg 12),.inc 13,
              .subW (.ptr 13) (.ptr 13) (.reg 13),.inc 13]
  | .idle => [.inc 13,.inc 13]
  | .minus => [.addW (.ptr 13) (.ptr 13) (.reg 12),.inc 13,
               .addW (.ptr 13) (.ptr 13) (.reg 13),.inc 13]

def changeOne := equal 14 15 (block (shift .plus))
  (equal 14 16 (block (shift .minus)) (block (shift .idle)))

structure Shifted (x y : Ctrl F P) (s : Role) : Prop where
  kept : ∀ i,i≠13 → y.index i=x.index i
  next : y.index 13=x.index 13+2
  val : ∀ i,i<x.index 13 ∨ x.index 13+2≤i → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result
  step : price y (x.index 13)=move s (price x (x.index 13)) (price x 12)

theorem altered (sc : Scalars P) (s : Role) (x : Ctrl F P) (hi : 16≤x.index 13) :
    Shifted x (after sc x (shift s)) s := by
  cases s <;> refine ⟨?_,rfl,?_,rfl,rfl,?_⟩
  all_goals try
    intro i m
    first
    | exact (set_ne _ _ m).trans (set_ne _ _ m)
    | have a : i≠x.index 13 := by omega
      have b : i≠x.index 13+1 := by omega
      simp [shift,after,act,setI,setV,Adr.atReg,put,a,b]
  all_goals
    apply ParityPrice.ext <;>
      simp [shift,after,act,setI,setV,put,Adr.atReg,price,move,show 13≠x.index 13 by omega] <;>
      rfl

theorem changeRun (sc : Scalars P) (u : Input F P) (s : Role)
    (h : x.index 14=code s) (one : x.index 15=1) (zero : x.index 16=0)
    (hi : 16≤x.index 13) :
    ∃ y,Runs sc u changeOne x y 10 ∧ Shifted x y s := by
  refine ⟨_,?_,altered sc s x hi⟩
  cases s <;> simp only [code] at h
  · exact (Runs.eq (h.trans one.symm) (straight sc u x (shift .plus)) _).mono (by decide)
  · exact (Runs.ne (by omega : x.index 14≠x.index 15)
      (Runs.ne (by omega : x.index 14≠x.index 16) (straight sc u x (shift .idle)) _) _).mono (by decide)
  exact (Runs.ne (by omega : x.index 14≠x.index 15)
    (Runs.eq (h.trans zero.symm) (straight sc u x (shift .minus)) _) _).mono (by decide)

#print axioms atHalf
#print axioms altered
#print axioms changeRun

end PortClockShift
