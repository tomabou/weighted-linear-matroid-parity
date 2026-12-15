import PortEventSpec

/-!
PC 87..141 scans one entry pair at a time. The initial incumbent is the
first penalty identity coordinate; on a legal even input it always exists.
The two comparisons on main price distinguish <, =, >; only equality
requires the auxiliary comparison. No classification is an extra opcode.
-/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def scanCode (tail : Program) : Program :=
  [.lit (.reg 11) 0,                           -- 87: row
   .lit (.reg 12) 16,                          -- 88: main price pointer
   .lit (.reg 13) 0,                           -- 89: count
   .le (.reg 1) (.reg 13) 95,                 -- 90: find penalty slot
   .inc (.reg 12) (.reg 12),
   .inc (.reg 12) (.reg 12),
   .inc (.reg 13) (.reg 13),
   .jump 90,                                   -- 94
   .mov (.reg 14) (.reg 12),                  -- 95: remember first penalty
   .le (.reg 4) (.reg 13) 101,                -- 96: find launch slot
   .inc (.reg 12) (.reg 12),
   .inc (.reg 12) (.reg 12),
   .inc (.reg 13) (.reg 13),
   .jump 96,                                   -- 100
   .inc (.reg 15) (.reg 12),                  -- 101: first launch tag
   .inc (.reg 16) (.reg 14),                  -- 102: first penalty tag
   .subW (.reg 9) (.ptr 14) (.ptr 12),         -- 103
   .subW (.reg 10) (.ptr 16) (.ptr 15),        -- 104
   .lit (.reg 17) 0,                           -- 105: field cursor
   .le (.reg 0) (.reg 11) 142,                -- 106: new row
   .lit (.reg 14) 16,
   .lit (.reg 16) 17,
   .lit (.reg 13) 0,
   .le (.reg 4) (.reg 13) 131,                -- 110: new pair
   .iszero (.ptr 17) 113,
   .jump 115,
   .inc (.reg 18) (.reg 17),
   .iszero (.ptr 18) 124,
   .subW (.reg 11) (.ptr 14) (.ptr 12),        -- 115: main gap
   .subW (.reg 12) (.ptr 16) (.ptr 15),        -- 116: tag gap
   .leW (.reg 11) (.reg 9) 119,
   .jump 124,                                  -- 118: incumbent stays
   .leW (.reg 9) (.reg 11) 121,
   .jump 122,                                  -- 120: strictly cheaper
   .leW (.reg 10) (.reg 12) 124,              -- 121: tied main
   .addW (.reg 9) (.reg 11) (.reg 2),          -- 122: replace incumbent
   .addW (.reg 10) (.reg 12) (.reg 2),
   .inc (.reg 17) (.reg 17),                   -- 124: advance field cursor
   .inc (.reg 17) (.reg 17),
   .inc (.reg 14) (.reg 14),
   .inc (.reg 14) (.reg 14),
   .inc (.reg 16) (.reg 14),
   .inc (.reg 13) (.reg 13),
   .jump 110,                                  -- 130
   .lit (.reg 13) 0,                           -- 131: skip the 2m inactive slots
   .le (.reg 0) (.reg 13) 137,
   .inc (.reg 17) (.reg 17),
   .inc (.reg 17) (.reg 17),
   .inc (.reg 13) (.reg 13),
   .jump 132,
   .inc (.reg 11) (.reg 11),                  -- 137: next row
   .inc (.reg 12) (.reg 12),
   .inc (.reg 12) (.reg 12),
   .inc (.reg 15) (.reg 12),
   .jump 106] ++ tail                          -- 141

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

abbrev execute (u : Input F P) := runS (scanCode tail) sc u

theorem fetch {n : Nat} (pc : y.pc = 87 + n) :
    execute tail sc u y = decode sc u y ((scanCode tail).getD n .abort) := by
  unfold execute runS runL step code
  rw [pc, Nat.add_comm 87 n]
  rfl

section State
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem Same.moved (s : Same x y) {pc : Nat} : Same x (jump y pc) := ⟨s.idx,s.val,s.field,s.res⟩

theorem Same.index (s : Same x y) {pc k v : Nat} (high : 6 < k) : Same x (ParityRectRun.idx y pc k v) := by
  refine ⟨?_,s.val,s.field,s.res⟩
  intro l hl
  change ParityMachine.put y.index k v l = _
  rw [ParityMachine.put,ite_eq_right (by omega)]
  exact s.idx _ hl

theorem Same.value (s : Same x y) {pc k : Nat} {v : P} (low : 6 < k) (high : k < 16) :
    Same x (ParityRectRun.val y pc k v) := by
  refine ⟨s.idx,?_,s.field,s.res⟩
  intro l hl
  change ParityMachine.put y.value k v l = _
  rw [ParityMachine.put,ite_eq_right (by omega)]
  exact s.val _ hl

structure Seek (u : Input F P) (x y : Ctrl F P) (j p : Nat) : Prop where
  pc : y.pc = p
  same : Same x y
  row : y.index 11 = 0
  main : y.index 12 = slot j
  num : y.index 13 = j

structure Track (u : Input F P) (x y : Ctrl F P) (i p : Nat) : Prop where
  pc : y.pc = p
  same : Same x y
  row : y.index 11 = i
  main : y.index 12 = slot (count u + i)
  aux : y.index 15 = slot (count u + i)+1
end State

structure ScanRow (u : Input F P) (x y : Ctrl F P) (i : Nat) : Prop where
  track : Track u x y i 106
  field : y.index 17 = loc u i 0
  opt : Least u x i 0 (best y)

structure Axis (u : Input F P) (x y : Ctrl F P) (i j p : Nat) : Prop where
  track : Track u x y i p
  field : y.index 17 = loc u i (2*j)
  num : y.index 13 = j
  main : y.index 14 = slot j
  aux : y.index 16 = slot j + 1

structure Scan (u : Input F P) (x y : Ctrl F P) (i j p k : Nat) : Prop where
  axis : Axis u x y i j p
  opt : Least u x i k (best y)

theorem initCount (h : Begin sc u x) :
    ∃ y, Segment (execute tail sc u) x y 3 ∧ Seek u x y 0 90 := by
  let a := idx x 88 11 0
  let b := idx a 89 12 16
  let c := idx b 90 13 0
  have h₁ : execute tail sc u x = .step a := by
    rw [fetch tail sc (n:=0) h.pc]
    simp [scanCode,List.getD,decode,Adr.atReg,h.pc,a,idx]
  have h₂ : execute tail sc u a = .step b := by
    rw [fetch tail sc (n:=1) (y:=a) rfl]
    simp [scanCode,List.getD,decode,Adr.atReg,a,b,idx]
  have h₃ : execute tail sc u b = .step c := by
    rw [fetch tail sc (n:=2) (y:=b) rfl]
    simp [scanCode,List.getD,decode,Adr.atReg,b,c,idx]
  exact ⟨c,.go h₁ (.go h₂ (.go h₃ (.stay _))),rfl,
    (((Same.refl x).index (k:=11) (pc:=88) (v:=0) (by decide)).index (k:=12) (pc:=89) (v:=16) (by decide)).index (k:=13) (by decide),rfl,rfl,rfl⟩

#print axioms fetch
#print axioms initCount
end PortEvent

