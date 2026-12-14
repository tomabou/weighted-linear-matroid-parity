import PortFreshBank

/-!
Recover the persistent queue address from header, archived count and
rank. All pointer hops and fixed multiplications are unary instructions.
The same addressing prefix is reused for a pop at any later time.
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


def address (t : Table) :=
  PortRoster.entry t ;;ₚ
    block [.mov 14 10,.dec 14,.get 14 14] ;;ₚ
    hop 12 13 2 ;;ₚ block [.mov 10 12] ;;ₚ hop 10 (header t) 1

theorem addressRun (sc : Scalars P) (h : Space t u x) :
    ∃ y, Runs sc u (address t) x y (42*physical u.n+25) ∧ Untouched x y 10 21 ∧
      y.index 10=base t u ∧ y.index 12=extent t u ∧ y.index 13=count u ∧ y.index 14=u.m := by
  obtain ⟨w,g,k,f,o,c⟩ := PortRoster.entryRun sc h.toLayout
  have hi := before t u
  let a := after sc w [.mov 14 10,.dec 14,.get 14 14]
  have ar : a.index 14=u.m := by
    change (setI (setI w 14 (w.index 10)) 14 (w.index 10-1)).index (w.index 10-1)=_
    have e : w.index 10-1=archive t u.n+5 := by rw [f];unfold flags;omega
    rw [e,set_ne _ _ (by omega),set_ne _ _ (by omega),k.same _ (by omega),h.rank]
  have arfix (i : Nat) (hi : i≠14) : a.index i=w.index i := by
    simp only [a,after,act,set_ne _ _ hi]
  have b := hopRun sc u a 12 13 2 (by decide) (by decide) (by decide)
  rw [arfix _ (by decide),c] at b
  let v := jumped a 12 2 (count u)
  have ptr : v.index 12=extent t u := by
    change a.index 12+count u*2=_
    rw [arfix _ (by decide),o]
    unfold extent positions queueBase;omega
  let l := setI v 10 (v.index 12)
  have dim : l.index (header t)=physical u.n := by
    unfold l v jumped
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      arfix _ (by omega),k.same _ (by omega),h.dim]
    rfl
  have m : Runs sc u (block [.mov 10 12]) v l 1 := straight sc u v _
  have d := hopRun sc u l 10 (header t) 1 (by omega) (by decide) (by omega)
  rw [dim] at d
  let y := jumped l 10 1 (physical u.n)
  have kept (i : Nat) (lo : i<10 ∨ 12<i) : y.index i=a.index i := by
    unfold y l v jumped
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_ne _ _ (by omega),set_ne _ _ (by omega)]
  refine ⟨y,(g.seq ((straight sc u w [.mov 14 10,.dec 14,.get 14 14]).seq
    (b.seq (m.seq d)))).mono ?_,⟨?_,k.field,k.val,k.res⟩,?_,ptr,
    (kept _ (by omega)).trans ((arfix _ (by decide)).trans c),
    (kept _ (by omega)).trans ar⟩
  · have s := h.small
    change 32*(64*u.n)+13+(3+(count u*5+2+(1+(physical u.n*4+2))))≤_
    unfold physical;omega
  · intro i low
    exact (kept _ (by omega)).trans ((arfix _ (by omega)).trans (k.same _ low))
  change v.index 12+physical u.n*1=_
  rw [ptr,Nat.mul_one];rfl

def setCap := block [.lit 15 0] ;;ₚ hop 15 13 6 ;;ₚ hop 15 14 6

theorem setCapRun (sc : Scalars P) (e : u.m%2=0) (l : u.m≤u.n)
    (c : x.index 13=count u) (a : x.index 14=u.m) :
    ∃ y, Runs sc u setCap x y (18*physical u.n+5) ∧ Untouched x y 10 21 ∧
      y.index 10=x.index 10 ∧ y.index 12=x.index 12 ∧ y.index 15=cap u := by
  let w := setI x 15 0
  have p : Runs sc u (block [.lit 15 0]) x w 1 := straight sc u x _
  have r := hopRun sc u w 15 13 6 (by decide) (by decide) (by decide)
  have h : w.index 13=count u := c
  rw [h] at r
  let v := jumped w 15 6 (count u)
  have b : v.index 14=u.m := a
  have s := hopRun sc u v 15 14 6 (by decide) (by decide) (by decide)
  rw [b] at s
  let y := jumped v 15 6 u.m
  refine ⟨y,(p.seq (r.seq s)).mono ?_,⟨?_,rfl,rfl,rfl⟩,rfl,rfl,?_⟩
  · unfold physical count Input.n at *
    omega
  · intro i hi
    unfold y v w jumped
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_ne _ _ (by omega),set_ne _ _ (by omega)]
  change 0+count u*6+u.m*6=cap u
  rw [available u e]
  omega

#print axioms addressRun
#print axioms setCapRun
end PortFreshBank
