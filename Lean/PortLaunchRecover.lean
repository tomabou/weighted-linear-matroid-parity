import PortLaunchArchive

/-! Physical inverse of the first winning-bid and clock registers.
No stored immutable winner metadata, snapshots of the pre-pivot
controller or access to the original oracle are necessary here. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice ParityGrowth SinglePortStart
  PortController PortPivot PortEvent PortChart
open ParityPriceDigits (count)

theorem lastAt (f : Nat → Prop) [DecidablePred f] {n j : Nat}
    (hit : j < n) (m : f j) (maximal : ∀ i < n, f i → i ≤ j) :
    (PortPivot.last f n).getD 0 = j := by
  have h := last_spec f n
  cases e : PortPivot.last f n with
  | none =>
    rw [e] at h
    exact False.elim (h j hit m)
  | some i =>
    rw [e] at h
    exact Nat.le_antisymm (maximal i h.1 h.2.1) (h.2.2 j hit m)

variable {F P : Type} [IntModule P] [LE P] [DecidableLE P]

def signedTime (u : Input F P) (sc : Scalars P) (y : Ctrl F P) :=
  let j := count u
  let p := (⟨sc.half (quote sc u j),sc.half (tag sc j)⟩ : Lex P)
  p - read u y (2*j+1)

variable [Field F] [DecidableEq F] {D : Job F P} {y : Ctrl F P}

theorem exactTime (s : Signed D y) : signedTime D.u D.sc y = stamp D := by
  have n : count D.u < grand D.u := Nat.lt_add_of_pos_right D.legal.1
  have b := totalColumns D.u D.even
  have no := (high D n (Nat.le_refl _)).1
  have pair : (⟨D.sc.half (quote D.sc D.u (count D.u)),D.sc.half (tag D.sc (count D.u))⟩ : Lex P)
      = pairPrice D.x (count D.u) :=
    ParityPrice.ext (D.stamped _ n).1.symm (D.stamped _ n).2.symm
  unfold signedTime
  dsimp only
  rw [pair,readExact s (by omega)]
  change pairPrice D.x _ - resumeH D.u D.sc D.x D.d _ = stamp D
  unfold B at no
  rw [resumeH,ite_eq_right no,atPrice]
  simp only [show (2*count D.u+1)/2=count D.u by omega, Nat.lt_irrefl,ite_false,
    ite_eq_right (show ¬(2*count D.u+1)%2=0 by omega)]
  unfold stamp
  grind

variable [DecidableEq P]

def bid (u : Input F P) (sc : Scalars P) (y : Ctrl F P) : Bid :=
  let f := fun j => occupied u sc y j = true
  let g := fun j => occupied u sc y (count u+j) ≠ true
  let top := (PortPivot.last g u.m).getD 0
  ⟨(PortPivot.last f (count u)).getD 0,top,(PortPivot.last g top).getD 0⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem exactBid (s : Signed D y) : bid D.u D.sc y = D.d := by
  have ordinaryAt (i : Nat) (m : i < count D.u) :
      occupied D.u D.sc y i = true ↔ i = D.d.line :=
    (decode s (Nat.lt_of_lt_of_le m (Nat.le_add_right ..))).trans
      (ordinary_member D.even D.offer m).1
  have launchAt (i : Nat) (m : i < D.u.m) :
      occupied D.u D.sc y (count D.u + i) ≠ true ↔ i = D.d.mate ∨ i = D.d.top := by
    have h : count D.u+i < grand D.u := Nat.add_lt_add_left m _
    rw [Ne,decode s h,(high D h (Nat.le_add_right ..)).2]
    omega
  have low := D.offer.down
  have line := lastAt (fun j => occupied D.u D.sc y j = true)
    D.offer.line ((ordinaryAt _ D.offer.line).mpr rfl)
    (fun j h m => Nat.le_of_eq ((ordinaryAt _ h).mp m))
  let g := fun j => occupied D.u D.sc y (count D.u+j) ≠ true
  have top := lastAt g D.offer.row ((launchAt _ D.offer.row).mpr (.inr rfl))
    (fun i h m => by have := (launchAt _ h).mp m; omega)
  have mate := lastAt g low ((launchAt _ D.offer.col).mpr (.inl rfl))
    (fun i h m => by have := (launchAt _ (Nat.lt_trans h D.offer.row)).mp m; omega)
  unfold bid
  change (⟨_,(PortPivot.last g D.u.m).getD 0,
    (PortPivot.last g ((PortPivot.last g D.u.m).getD 0)).getD 0⟩ : Bid) = D.d
  rw [line,top,mate]

#print axioms lastAt
#print axioms exactTime
#print axioms exactBid

end PortLaunch
