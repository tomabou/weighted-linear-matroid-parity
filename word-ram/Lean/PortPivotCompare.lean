import PortPivotFirst

/-! A constant-time equivalent comparison of two scored bids. There is no need to fetch a launch price: its main coordinate is common, and the tag order is descending in top/mate and ascending in line. -/
namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

variable {a b r s : Nat} {d : Bid}
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]


variable {e : Bid}

def mainKey (x : Ctrl F P) (d : Bid) := x.value (slot d.line)
def rowKey (d e : Bid) := e.top < d.top ∨ e.top=d.top ∧ (e.mate < d.mate ∨ e.mate=d.mate ∧ d.line ≤ e.line)

def cheaper (x : Ctrl F P) (d e : Bid) :=
  mainKey x d ≤ mainKey x e ∧ (mainKey x e ≤ mainKey x d → rowKey d e)

theorem four (a b c d k : Nat) (ha : a<k) (hb : b<k) (hc : c<k) (hd : d<k) :
    (32:Int)^a + 32^b + 32^c + 32^d < 32^k := by
  have dom (i : Nat) (hi : i<k) : (32:Int)^i ≤ 32^(k-1) := by
    by_cases e : i=k-1
    · exact e ▸ Int.le_refl _
    · exact Int.le_of_lt (Int.pow_lt_pow_of_lt (a:=32) (by decide) (by omega))
  have step := Int.pow_succ (32:Int) (k-1)
  rw [show (k-1).succ=k by omega] at step
  have pa : 0 < (32:Int)^a := Int.pow_pos (by decide)
  have da := dom _ ha
  have db := dom _ hb
  have dc := dom _ hc
  have dd := dom _ hd
  omega

omit [Field F] [DecidableEq F] in
theorem fourDigits (p : Written sc u x (grand u)) {a b c d k : Nat} (cap : k < grand u)
    (ha : a<k) (hb : b<k) (hc : c<k) (hd : d<k) :
    digit x a + digit x b + digit x c + digit x d < digit x k := by
  have h := ParityPriceDigits.monotone sc _ _ (four _ _ _ _ _ ha hb hc hd)
  rw [IntModule.add_zsmul,IntModule.add_zsmul,IntModule.add_zsmul] at h
  have ea := twiceDigit p (Nat.lt_trans ha cap)
  have eb := twiceDigit p (Nat.lt_trans hb cap)
  have ec := twiceDigit p (Nat.lt_trans hc cap)
  have ed := twiceDigit p (Nat.lt_trans hd cap)
  have ek := twiceDigit p cap
  unfold ParityPrice.tag at ea eb ec ed ek
  grind

omit [DecidableEq F] in
theorem row_key (p : Written sc u x (grand u)) (o : Offer u d.line d.top d.mate)
    (q : Offer u e.line e.top e.mate) (h : rowKey d e) :
    (score u x d).aux ≤ (score u x e).aux := by
  change (digit x d.line - digit x (count u+d.top)) + (digit x d.line - digit x (count u+d.mate)) ≤
    (digit x e.line - digit x (count u+e.top)) + (digit x e.line - digit x (count u+e.mate))
  have lt := o.line
  have le := q.line
  have et := q.down
  have cap (a : Nat) (hi : a < u.m) : count u+a < grand u := by unfold grand;omega
  have dl := posDigit p (show e.line < grand u by unfold grand;omega)
  rcases h with above|⟨te,below|⟨me,jl⟩⟩
  · have m := posDigit p (cap _ o.col)
    have z := fourDigits p (cap _ o.row) (a:=d.line) (b:=d.line)
      (c:=count u+e.top) (d:=count u+e.mate) (by omega) (by omega) (by omega) (by omega)
    grind
  · have z := fourDigits p (cap _ o.col) (a:=d.line) (b:=d.line)
      (c:=count u+e.mate) (d:=e.line) (by omega) (by omega) (by omega) (by omega)
    rw [te]; grind
  · rw [te,me]
    by_cases eq : d.line = e.line
    · rw [eq]; exact Std.le_refl _
    · have z := lessDigit p (show e.line < grand u by unfold grand;omega)
        (show d.line < e.line by omega)
      grind

omit [Field F] [DecidableEq F] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P] in
theorem common (p : Written sc u x (grand u)) (hi : i < u.m) :
    x.value (slot (count u+i)) = sc.half (-(height u sc + height u sc)) := by
  rw [(p _ (by unfold grand;omega)).1]
  unfold quote count
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

omit [DecidableEq F] in
theorem cheap (p : Written sc u x (grand u)) (o : Offer u d.line d.top d.mate)
    (q : Offer u e.line e.top e.mate) (h : cheaper x d e) :
    score u x d ≤ score u x e := by
  have first (v : Bid) (w : Offer u v.line v.top v.mate) :
      (score u x v).main = (mainKey x v - sc.half (-(height u sc + height u sc))) +
        (mainKey x v - sc.half (-(height u sc + height u sc))) := by
    change mainKey x v - x.value (slot (count u+v.top)) +
      (mainKey x v - x.value (slot (count u+v.mate))) = _
    rw [common p w.row,common p w.col]
  rw [ParityPrice.compare,first _ o,first _ q]
  obtain ⟨le,when⟩ := h
  refine ⟨by grind,fun rev => row_key p o q (when (by grind))⟩

end PortPivot

