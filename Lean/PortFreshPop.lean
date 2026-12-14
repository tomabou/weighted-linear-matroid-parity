import PortFreshAddress

/-!
Read and consume exactly the next member of the queue. The instruction
sequence is independent of queue length and no inverse rank/select
operation is assumed. Registers 22 and 23 receive adjacent raw labels.
-/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


def readNext := block [.get 11 10,.get 22 11,.mov 23 22,.inc 23,.inc 11,.save 10 11]
def pop (t : Table) := address t ;;ₚ readNext

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Stored.advance (h : Stored t u x (i::xs))
    (next : y.index (base t u)=x.index (base t u)+1)
    (keep : ∀ j, base t u<j → y.index j=x.index j) : Stored t u y xs := by
  have a := h.low
  have b := h.fit
  rw [List.length_cons] at b
  refine ⟨by omega,by omega,?_⟩
  intro j l hj
  rw [next,keep _ (by omega),show x.index (base t u)+1+j=x.index (base t u)+(j+1) by omega]
  exact h.entries (j+1) l hj

theorem readNextRun (sc : Scalars P) (h : Stored t u x (i::xs)) (b : x.index 10=base t u) :
    ∃ y, Runs sc u readNext x y 6 ∧ Frame t u x y ∧ Stored t u y xs ∧
      y.index 22=2*i ∧ y.index 23=2*i+1 := by
  have hi := before t u
  have lo := h.low
  let p := x.index (base t u)
  have v : x.index p=2*i := h.entries 0 i rfl
  let w := setI x 11 p
  let l := setI w 22 (2*i)
  let r := setI (setI l 23 (2*i)) 23 (2*i+1)
  let z := setI r 11 (p+1)
  let y := setI z (base t u) (p+1)
  have read : w.index (w.index 11)=2*i := by
    change w.index p=_
    rw [show w=setI x 11 p by rfl,set_ne _ _ (by unfold p;omega),v]
  have g : Runs sc u readNext x y 6 := by
    have run := straight sc u x [.get 11 10,.get 22 11,.mov 23 22,.inc 23,.inc 11,.save 10 11]
    have eq : after sc x [.get 11 10,.get 22 11,.mov 23 22,.inc 23,.inc 11,.save 10 11]=y := by
      change after sc (setI x 11 (x.index (x.index 10)))
        [.get 22 11,.mov 23 22,.inc 23,.inc 11,.save 10 11]=_
      rw [b]
      change after sc w [.get 22 11,.mov 23 22,.inc 23,.inc 11,.save 10 11]=_
      rw [after,act,read]
      change setI z (x.index 10) (p+1)=y
      rw [b]
    rw [eq] at run
    exact run
  have same (j : Nat) (a : j<10 ∨ 23<j) (c : j≠base t u) : y.index j=x.index j := by
    unfold y z r l w
    simp only [set_ne _ _ (show j≠11 by omega),set_ne _ _ (show j≠22 by omega),
      set_ne _ _ (show j≠23 by omega),set_ne _ _ c]
  have changed : y.index (base t u)=p+1 := set_eq _ _ _
  refine ⟨y,g,⟨fun j a hb=>same _ a (by unfold top at hb;omega),rfl,rfl,rfl⟩,
    h.advance changed (fun _ e=>same _ (by omega) (by omega)),?_,?_⟩
  · unfold y
    rw [set_ne _ _ (by omega)]
    rfl
  unfold y
  rw [set_ne _ _ (by omega)]
  rfl

theorem popRun (sc : Scalars P) (lay : Space t u x) (h : Stored t u x (i::xs)) :
    ∃ y, Runs sc u (pop t) x y (42*physical u.n+31) ∧ Frame t u x y ∧
      Stored t u y xs ∧ y.index 22=2*i ∧ y.index 23=2*i+1 := by
  obtain ⟨v,a,b,c,_⟩ := addressRun sc lay
  have hi := before t u
  have state : Stored t u v (i::xs) := h.keep (fun j l _=>b.same j (by omega))
  obtain ⟨y,q,f,m,l,r⟩ := readNextRun sc state c
  exact ⟨y,(a.seq q).mono (by omega),(Frame.scratch _ _ (by decide) (by decide) b).trans f,
    m,l,r⟩

#print axioms readNextRun
#print axioms popRun
end PortFreshBank
