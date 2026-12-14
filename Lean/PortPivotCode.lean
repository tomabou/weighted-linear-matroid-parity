import PortPivotCompare

/-! PC 192–256. A literal, uniform suffix of the earlier live machine. Only six temporary field cells, past the entire loaded table, are touched. All comparisons are lexically exact without manipulating tag powers. -/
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


def suffix (tail : Program) : Program :=
  [.inc (.reg 20) (.reg 6),                 -- 192
   .inc (.reg 21) (.reg 20),                -- 193
   .inc (.reg 22) (.reg 21),                -- 194
   .inc (.reg 23) (.reg 22),                -- 195
   .inc (.reg 24) (.reg 23),                -- 196
   .lit (.reg 25) 0,                        -- 197
   .lit (.reg 26) 0,                        -- 198
   .lit (.reg 27) 1,                        -- 199
   .lit (.reg 28) 16,                       -- 200
   .lit (.reg 29) 0,                        -- 201
   .mov (.reg 30) (.reg 4),                 -- 202
   .le (.reg 4) (.reg 25) 251,              -- 203 next
   .le (.reg 1) (.reg 25) 223,              -- 204
   .mov (.reg 34) (.reg 0),                 -- 205
   .le (.reg 34) (.reg 2) 243,              -- 206 scan
   .dec (.reg 34) (.reg 34),                -- 207
   .entry (.ptr 6) (.reg 34) (.reg 26),     -- 208
   .entry (.ptr 20) (.reg 34) (.reg 27),    -- 209
   .iszero (.ptr 6) 212,                    -- 210
   .jump 213,                               -- 211
   .iszero (.ptr 20) 206,                   -- 212 check
   .mov (.reg 35) (.reg 34),                -- 213 found
   .le (.reg 35) (.reg 2) 243,              -- 214 follow
   .dec (.reg 35) (.reg 35),                -- 215
   .entry (.ptr 21) (.reg 35) (.reg 26),    -- 216
   .entry (.ptr 22) (.reg 35) (.reg 27),    -- 217
   .prod (.ptr 23) (.ptr 6) (.ptr 22),      -- 218
   .prod (.ptr 24) (.ptr 20) (.ptr 21),     -- 219
   .minus (.ptr 23) (.ptr 23) (.ptr 24),    -- 220
   .iszero (.ptr 23) 214,                   -- 221
   .jump 228,                               -- 222
   .mov (.reg 35) (.reg 29),                -- 223 pad
   .inc (.reg 34) (.reg 29),                -- 224
   .inc (.reg 29) (.reg 29),                -- 225
   .inc (.reg 29) (.reg 29),                -- 226
   .jump 228,                               -- 227
   .le (.reg 4) (.reg 30) 239,              -- 228 compare
   .leW (.ptr 28) (.ptr 33) 231,            -- 229
   .jump 243,                               -- 230
   .leW (.ptr 33) (.ptr 28) 233,            -- 231 cost
   .jump 239,                               -- 232
   .le (.reg 34) (.reg 31) 235,             -- 233 top
   .jump 239,                               -- 234
   .le (.reg 31) (.reg 34) 237,             -- 235 sameTop
   .jump 243,                               -- 236
   .le (.reg 35) (.reg 32) 243,             -- 237 mate
   .jump 239,                               -- 238
   .mov (.reg 30) (.reg 25),                -- 239 take
   .mov (.reg 31) (.reg 34),                -- 240
   .mov (.reg 32) (.reg 35),                -- 241
   .mov (.reg 33) (.reg 28),                -- 242
   .inc (.reg 25) (.reg 25),                -- 243 advance
   .inc (.reg 26) (.reg 26),                -- 244
   .inc (.reg 26) (.reg 26),                -- 245
   .inc (.reg 27) (.reg 27),                -- 246
   .inc (.reg 27) (.reg 27),                -- 247
   .inc (.reg 28) (.reg 28),                -- 248
   .inc (.reg 28) (.reg 28),                -- 249
   .jump 203,                               -- 250
   .minus (.ptr 6) (.ptr 6) (.ptr 6),       -- 251 exit
   .minus (.ptr 20) (.ptr 20) (.ptr 20),    -- 252
   .minus (.ptr 21) (.ptr 21) (.ptr 21),    -- 253
   .minus (.ptr 22) (.ptr 22) (.ptr 22),    -- 254
   .minus (.ptr 23) (.ptr 23) (.ptr 23),    -- 255
   .minus (.ptr 24) (.ptr 24) (.ptr 24)] ++ tail -- 256

abbrev live (u : Input F P) := locate (suffix tail) sc u

theorem pc {n : Nat} (h : y.pc = 192 + n) :
    live tail sc u y = decode sc u y ((suffix tail).getD n .abort) := by
  unfold live locate execute runS runL step code
  rw [h,Nat.add_comm 192 n]
  rfl

def record (y : Ctrl F P) : Bid := ⟨y.index 30,y.index 31,y.index 32⟩

section Keep
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

def floor (u : Input F P) := u.m * span u

structure Protect (u : Input F P) (x y : Ctrl F P) : Prop where
  saved : ∀ k < 20, y.index k = x.index k
  vals : y.value = x.value
  field : ∀ k, k < floor u ∨ floor u+6 ≤ k → y.field k = x.field k
  result : y.result = x.result
  rows : y.index 0 = u.m
  cols : y.index 1 = u.g
  zero : y.index 2 = 0
  bound : y.index 4 = count u
  s0 : y.index 6 = floor u
  s1 : y.index 20 = floor u+1
  s2 : y.index 21 = floor u+2
  s3 : y.index 22 = floor u+3
  s4 : y.index 23 = floor u+4
  s5 : y.index 24 = floor u+5

variable {k pos : Nat}

theorem Protect.edit (h : Protect u x y) {v : Nat} (hk : 25 ≤ k) :
    Protect u x (idx y pos k v) := by
  have g (r : Nat) (hr : r < 25) : (idx y pos k v).index r = y.index r := by
    change ParityMachine.put y.index k v r = _
    rw [ParityMachine.put,ite_eq_right (by omega)]
  exact ⟨fun r hr => (g r (by omega)).trans (h.saved r hr),h.vals,h.field,h.result,
    (g 0 (by decide)).trans h.rows,(g 1 (by decide)).trans h.cols,
    (g 2 (by decide)).trans h.zero,(g 4 (by decide)).trans h.bound,
    (g 6 (by decide)).trans h.s0,(g 20 (by decide)).trans h.s1,(g 21 (by decide)).trans h.s2,
    (g 22 (by decide)).trans h.s3,(g 23 (by decide)).trans h.s4,(g 24 (by decide)).trans h.s5⟩

theorem Protect.write (h : Protect u x y) {v : F} (hk : floor u ≤ k ∧ k < floor u+6) :
    Protect u x (fld y pos k v) := by
  refine ⟨h.saved,h.vals,?_,h.result,h.rows,h.cols,h.zero,h.bound,
    h.s0,h.s1,h.s2,h.s3,h.s4,h.s5⟩
  intro r hr
  change ParityMachine.put y.field k v r = _
  rw [ParityMachine.put,ite_eq_right (by omega),h.field r hr]

theorem Protect.move (h : Protect u x y) : Protect u x (jump y pos) :=
  ⟨h.saved,h.vals,h.field,h.result,h.rows,h.cols,h.zero,h.bound,h.s0,h.s1,h.s2,h.s3,h.s4,h.s5⟩

variable {f : Nat}
structure Pointers (u : Input F P) (x y : Ctrl F P) (j f : Nat) : Prop where
  keep : Protect u x y
  line : y.index 25 = j
  left : y.index 26 = 2*j
  right : y.index 27 = 2*j+1
  price : y.index 28 = slot j
  pad : y.index 29 = 2*(f-u.g)

theorem Pointers.edit (h : Pointers u x y j f) {v : Nat} (hk : 30 ≤ k) :
    Pointers u x (idx y pos k v) j f := by
  have g (r : Nat) (hr : r < 30) : (idx y pos k v).index r = y.index r := by
    change ParityMachine.put y.index k v r = _
    rw [ParityMachine.put,ite_eq_right (by omega)]
  exact ⟨h.keep.edit (by omega),(g 25 (by decide)).trans h.line,(g 26 (by decide)).trans h.left,
    (g 27 (by decide)).trans h.right,(g 28 (by decide)).trans h.price,(g 29 (by decide)).trans h.pad⟩

theorem Pointers.write (h : Pointers u x y j f) {v : F} (hk : floor u ≤ k ∧ k < floor u+6) :
    Pointers u x (fld y pos k v) j f :=
  ⟨h.keep.write hk,h.line,h.left,h.right,h.price,h.pad⟩

theorem Pointers.move (h : Pointers u x y j f) : Pointers u x (jump y pos) j f :=
  ⟨h.keep.move,h.line,h.left,h.right,h.price,h.pad⟩

theorem Pointers.actual (h : Pointers u x y j j) (hj : j < u.g) : Pointers u x y j (j+1) :=
  ⟨h.keep,h.line,h.left,h.right,h.price,h.pad.trans (by omega)⟩

end Keep

def Queue (u : Input F P) (x y : Ctrl F P) (j : Nat) : Prop :=
  (y.index 30 = count u ∧ ∀ i < j, ∀ a b, ¬ Minor u i a b) ∨
  ((record y).line < j ∧ Offer u (record y).line (record y).top (record y).mate ∧
    y.index 33 = slot (record y).line ∧
    ∀ i < j, ∀ a b, Minor u i a b → score u x (record y) ≤ score u x ⟨i,a,b⟩)

structure Market (u : Input F P) (x y : Ctrl F P) (j : Nat) : Prop where
  ptr : Pointers u x y j (j+1)
  old : Queue u x y j

section
omit [DecidableEq F] [DecidableLE P]
variable {k pos : Nat}

theorem Queue.same (h : Queue u x y j) (r : record z = record y) (s : z.index 33 = y.index 33) :
    Queue u x z j := by
  have t : z.index 30 = y.index 30 := congrArg Bid.line r
  rw [Queue,r,s,t]
  exact h

theorem Market.edit (h : Market u x y j) {v : Nat} (hk : 34 ≤ k) :
    Market u x (idx y pos k v) j := by
  have g (r : Nat) (hr : r < 34) : (idx y pos k v).index r = y.index r := by
    change ParityMachine.put y.index k v r = _
    rw [ParityMachine.put,ite_eq_right (by omega)]
  refine ⟨h.ptr.edit (by omega),h.old.same ?_ (g 33 (by decide))⟩
  rw [record,record,g 30 (by decide),g 31 (by decide),g 32 (by decide)]

theorem Market.write (h : Market u x y j) {v : F} (hk : floor u ≤ k ∧ k < floor u+6) :
    Market u x (fld y pos k v) j :=
  ⟨h.ptr.write hk,h.old.same rfl rfl⟩

theorem Market.move (h : Market u x y j) : Market u x (jump y pos) j :=
  ⟨h.ptr.move,h.old.same rfl rfl⟩

structure Before (u : Input F P) (x y : Ctrl F P) (j : Nat) : Prop where
  pc : y.pc = 203
  ptr : Pointers u x y j j
  old : Queue u x y j

structure After (u : Input F P) (x y : Ctrl F P) (j : Nat) : Prop where
  pc : y.pc = 243
  ptr : Pointers u x y j (j+1)
  new : Queue u x y (j+1)

def current (y : Ctrl F P) : Bid := ⟨y.index 25,y.index 34,y.index 35⟩

structure Compare (u : Input F P) (x y : Ctrl F P) (j : Nat) : Prop where
  pc : y.pc=228
  openBid : Market u x y j
  offer : Offer u j (y.index 34) (y.index 35)

end
end PortPivot

