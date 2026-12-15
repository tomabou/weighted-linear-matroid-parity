import PortPivotFollower

/-! The full live minor scan: at most 15m+26 instructions for each original or padded line. Partial scans, row address formation, and failed pivot tests are charged. -/
namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

variable {a b r s : Nat} {d e : Bid}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem oneBid (s : Before u x y j) (p : Written sc u x (grand u)) (hj : j < count u) :
    ∃ z t, Segment (live tail sc u) y z t ∧ t ≤ 15*u.m+18 ∧ After u x z j := by
  by_cases pad : u.g ≤ j
  · obtain ⟨q,v,hq⟩ := penaltyStep tail sc s hj pad
    obtain ⟨z,t,w,ht,hz⟩ := update tail sc hq p
    exact ⟨_,_,join v w,by omega,hz⟩
  have orig : j < u.g := by omega
  obtain ⟨q,v,hq⟩ := inputStep tail sc s orig
  obtain ⟨z,t,w,ht,done|⟨a,top,hz,save⟩⟩ :=
    topScan tail sc hq (Nat.le_refl _) orig (by intro k hk le;omega)
  · exact ⟨_,_,join v w,by omega,done⟩
  obtain ⟨r,f,hr⟩ := beginFollow tail sc save hz
  have dead (k : Nat) (hk : k < u.m) (le : a ≤ k) : wedge u j a k = 0 := by
    apply Classical.byContradiction
    intro ne
    have := top.descend hk ne
    omega
  have := top.row
  obtain ⟨b,n,g,hn,done|bid⟩ := followScan tail sc hr top (Nat.le_refl _) orig dead
  · exact ⟨_,_,join v (join w (join f g)),by omega,done⟩
  · obtain ⟨c,m,l,hm,hc⟩ := update tail sc bid p
    exact ⟨_,_,join v (join w (join f (join g l))),by omega,hc⟩

theorem sweep (s : Before u x y j) (p : Written sc u x (grand u)) (k : Nat) (hk : j+k=count u) :
    ∃ z t, Segment (live tail sc u) y z t ∧ t ≤ k*(15*u.m+26) ∧ Before u x z (count u) := by
  induction k generalizing y j with
  | zero =>
    rw [Nat.add_zero] at hk
    subst j
    exact ⟨_,0,.stay _,Nat.zero_le _,s⟩
  | succ k ih =>
    obtain ⟨a,t,v,ht,ha⟩ := oneBid tail sc s p (by omega)
    obtain ⟨b,w,hb⟩ := advance tail sc ha
    obtain ⟨z,n,r,hn,hz⟩ := ih hb (by omega)
    rw [Nat.succ_mul]
    exact ⟨_,_,join v (join w r),by omega,hz⟩

end PortPivot

