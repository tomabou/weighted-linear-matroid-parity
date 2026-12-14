import PortArmSweep
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Two indexed stores followed by the fixed pointer increments.
Only the even word of a slot may change; its label is retained. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

structure Put (x y : Ctrl F P) (A T i : Nat) : Prop where
  keep : ∀ j,j<10 ∨ 21<j→j≠A+i→j≠slot T i→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Put.push (h : Frame x y A T i) (k : Put y z A T i) (lay : Range A T N) (hi : i<N) :
    Frame x z A T (i+1) := by
  have := lay.low
  have := lay.apart
  refine ⟨?_,?_,k.field.trans h.field,k.val.trans h.val,k.res.trans h.res⟩
  · intro j r a b
    unfold slot at b
    exact (k.keep _ r (by omega) (by unfold slot;omega)).trans
      (h.keep _ r (by omega) (by unfold slot;omega))
  intro j hj
  have a : slot T j+1≠A+i := by unfold slot;omega
  rw [k.keep _ (by unfold slot;omega) a (by unfold slot;omega)]
  by_cases e : j=i
  · subst j
    exact h.keep _ (by unfold slot;omega) (by unfold slot;omega) (.inr (Nat.le_succ _))
  exact h.odd _ (by omega)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem putRun (sc : Scalars P) (u : Input F P)
    (h : At x A T N t b L i) (lay : Range A T N) (hi : i<N) :
    ∃ y, Runs sc u (block write) x y 6 ∧ Put x y A T i ∧ At y A T N t b L (i+1) ∧
      y.index (A+i)=x.index 14 ∧ y.index (slot T i)=x.index 13 := by
  have low := lay.low
  have apart := lay.apart
  have large : 37≤slot T i := by unfold slot;omega
  have different : A+i≠slot T i := by unfold slot;omega
  let w := setI x (A+i) (x.index 14)
  let v := setI w (slot T i) (x.index 13)
  let code : List Atom := [.inc 10,.inc 12,.inc 12,.inc 15]
  let y := after sc v code
  have e : after sc x write=y := by
    have second : act sc w (.save 12 13)=v := by
      rw [act,show w.index 12=slot T i from (set_ne _ _ (by omega)).trans h.ptr,
        show w.index 13=x.index 13 from set_ne _ _ (by omega)]
    have first : act sc x (.save 10 14)=w := by rw [act,h.addr]
    simp only [write,after,first,second]
    rfl
  have start : Runs sc u (block write) x y 6 := by rw [←e];exact straight sc u x _
  have keep (j : Nat) (a : j≠10) (c : j≠12) (d : j≠15) : y.index j=v.index j := by
    simp [y,code,after,act,setI,put,a,c,d]
  have clean (j : Nat) (h : j<37) : v.index j=x.index j :=
    (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
  have same (j : Nat) (a : j<37) (c : j≠10) (d : j≠12) (e : j≠15) :
      y.index j=x.index j := (keep _ c d e).trans (clean _ a)
  refine ⟨y,start,⟨?_,rfl,rfl,rfl⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro j r a b'
    rw [keep _ (by omega) (by omega) (by omega)]
    exact (set_ne _ _ b').trans (set_ne _ _ a)
  · change v.index 10+1=_
    rw [clean _ (by decide),h.addr,Nat.add_assoc]
  · change v.index 12+1+1=_
    rw [clean _ (by decide),h.ptr];unfold slot;omega
  · exact (same _ (by decide) (by decide) (by decide) (by decide)).trans h.zero
  · change v.index 15+1=_
    rw [clean _ (by decide),h.label]
  · exact (same _ (by decide) (by decide) (by decide) (by decide)).trans h.dim
  · exact (same _ (by decide) (by decide) (by decide) (by decide)).trans h.tip
  · exact (same _ (by decide) (by decide) (by decide) (by decide)).trans h.bud
  · exact (same _ (by decide) (by decide) (by decide) (by decide)).trans h.leader
  · rw [keep _ (by omega) (by omega) (by omega)]
    exact (set_ne _ _ different).trans (set_eq _ _ _)
  rw [keep _ (by omega) (by omega) (by omega)];exact set_eq _ _ _

#print axioms Put.push
#print axioms putRun
end PortArm
