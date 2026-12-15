import PortDigits

/-! PC142..192. Locate the sending root and the target line by ordered tag search, then read the two entries. The program avoids scanning the whole panel again for comparisons, but address formation is charged explicitly. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


def findCode (tail : Program) : Program :=
  [.lit (.reg 11) 0,                         -- 142: launch key candidate k
   .lit (.reg 12) 17,                        -- tag slot key k
   .addW (.reg 11) (.ptr 12) (.reg 10),     -- 144: p[k] + best.aux
   .leW (.reg 11) (.reg 2) 147,
   .jump 151,                                 -- first positive
   .inc (.reg 12) (.reg 12),
   .inc (.reg 12) (.reg 12),
   .inc (.reg 11) (.reg 11),
   .jump 144,
   .lit (.reg 13) 0,                         -- 151: target candidate j
   .lit (.reg 14) 17,
   .leW (.reg 11) (.ptr 14) 158,            -- 153: first tag ≥ computed target
   .inc (.reg 14) (.reg 14),
   .inc (.reg 14) (.reg 14),
   .inc (.reg 13) (.reg 13),
   .jump 153,
   .lit (.reg 15) 0,                         -- 158: field cursor
   .mov (.reg 16) (.reg 4),
   .le (.reg 11) (.reg 16) 176,             -- 160: scan skipped rows' addresses
   .lit (.reg 17) 0,
   .le (.reg 1) (.reg 17) 167,              -- 162: g pairs
   .inc (.reg 15) (.reg 15),
   .inc (.reg 15) (.reg 15),
   .inc (.reg 17) (.reg 17),
   .jump 162,
   .lit (.reg 17) 0,                         -- 167
   .le (.reg 0) (.reg 17) 174,              -- 168: m triples
   .inc (.reg 15) (.reg 15),
   .inc (.reg 15) (.reg 15),
   .inc (.reg 15) (.reg 15),
   .inc (.reg 17) (.reg 17),
   .jump 168,
   .inc (.reg 16) (.reg 16),                -- 174
   .jump 160,
   .lit (.reg 17) 0,                         -- 176: skip j ordinary pairs
   .le (.reg 13) (.reg 17) 182,
   .inc (.reg 15) (.reg 15),
   .inc (.reg 15) (.reg 15),
   .inc (.reg 17) (.reg 17),
   .jump 177,
   .lit (.reg 18) 0,                         -- 182: left gate by default
   .iszero (.ptr 15) 187,
   .inc (.reg 15) (.reg 15),
   .iszero (.ptr 15) 189,
   .jump 191,                                 -- both nonzero
   .inc (.reg 18) (.reg 18),                -- 187: right gate
   .inc (.reg 15) (.reg 15),
   .lit (.reg 19) 0,                         -- 189: unique gate
   .jump 192,
   .lit (.reg 19) 1] ++ tail                 -- 191: immediate same-root collision

abbrev locate (u : Input F P) := execute (findCode tail) sc u

theorem get {n : Nat} (pc : y.pc = 142 + n) :
    locate tail sc u y = decode sc u y ((findCode tail).getD n .abort) := by
  unfold locate execute runS runL step code
  rw [pc,Nat.add_comm 142 n]
  rfl

section
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

structure Keep (x y : Ctrl F P) : Prop where
  same : Same x y
  main : y.value 9 = x.value 9
  aux : y.value 10 = x.value 10

theorem Keep.refl (x : Ctrl F P) : Keep x x := ⟨Same.refl _,rfl,rfl⟩
theorem Keep.moved {p : Nat} (h : Keep x y) : Keep x (jump y p) := ⟨h.same.moved,h.main,h.aux⟩
theorem Keep.index {p k v : Nat} (h : Keep x y) (hk : 6 < k) : Keep x (idx y p k v) :=
  ⟨h.same.index hk,h.main,h.aux⟩
theorem Keep.value {p : Nat} {v : P} (h : Keep x y) : Keep x (val y p 11 v) :=
  ⟨h.same.value (by decide) (by decide),h.main,h.aux⟩
theorem Keep.word (h : Keep x y) (j : Nat) : digit y j = digit x j :=
  h.same.val _ (by unfold slot;omega)

structure FindRoot (x y : Ctrl F P) (k : Nat) : Prop where
  pc : y.pc = 144
  keep : Keep x y
  key : y.index 11 = k
  tag : y.index 12 = slot k+1

structure FindPair (u : Input F P) (x y : Ctrl F P) (i j k : Nat) : Prop where
  pc : y.pc = 153
  keep : Keep x y
  key : y.index 11 = count u+i
  tag : y.index 12 = slot (count u+i)+1
  target : y.value 11 = digit x j
  pos : y.index 13 = k
  ptr : y.index 14 = slot k+1

structure Keys (u : Input F P) (x y : Ctrl F P) (i j : Nat) : Prop where
  keep : Keep x y
  row : y.index 11 = count u+i
  col : y.index 13 = j

theorem Keys.moved {p : Nat} (h : Keys u x y i j) : Keys u x (jump y p) i j :=
  ⟨h.keep.moved,h.row,h.col⟩
theorem Keys.index {p k v : Nat} (h : Keys u x y i j) (hk : 13 < k) : Keys u x (idx y p k v) i j := by
  refine ⟨h.keep.index (by omega),?_,?_⟩
  · change ParityMachine.put y.index k v 11 = _
    rw [ParityMachine.put,ite_eq_right (by omega),h.row]
  · change ParityMachine.put y.index k v 13 = _
    rw [ParityMachine.put,ite_eq_right (by omega),h.col]

end

#print axioms get
end PortEvent
