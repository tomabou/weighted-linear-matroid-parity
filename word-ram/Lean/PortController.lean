import SinglePortStart
import FiveMachine
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
One finite controller for all shapes, fields and scalar groups.
Only the core starts at address 32. Its success exit is a jump to address 22.
The initial radius and both costs are computed from the actual weight tape.
No cost, optimum or certificate is supplied as a machine instruction.
-/
namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun ParitySquare
open SinglePortStart ParityPad ParityLayout ParityBud ParityTerminal

set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

def program (body : Program) : Program :=
  [.mov (.reg 3) (.reg 0),                  -- 0: remaining m
   .mov (.reg 4) (.reg 1),                  -- 1: g
   .le (.reg 3) (.reg 2) 9,                 -- 2
   .dec (.reg 3) (.reg 3),
   .le (.reg 3) (.reg 2) 8,                 -- 4: odd
   .dec (.reg 3) (.reg 3),
   .inc (.reg 4) (.reg 4),                  -- 6: g + processed pairs
   .jump 2,
   .no,                                     -- 8
   .le (.reg 1) (.reg 5) 16,                -- 9: next weight?
   .weight (.reg 1) (.reg 5),
   .leW (.reg 2) (.reg 1) 13,               -- 11: nonnegative
   .subW (.reg 1) (.reg 2) (.reg 1),
   .addW (.reg 0) (.reg 0) (.reg 1),         -- 13: accumulate absolute value
   .inc (.reg 5) (.reg 5),
   .jump 9,
   .unitW (.reg 3),                         -- 16
   .addW (.reg 4) (.reg 0) (.reg 3),         -- H
   .addW (.reg 5) (.reg 4) (.reg 0),         -- M
   .addW (.reg 6) (.reg 4) (.reg 4),
   .subW (.reg 6) (.reg 2) (.reg 6),         -- -2H
   .jump 32,                                -- 21: enter core
   .le (.reg 4) (.reg 1) 26,                -- 22: penalty pairs first
   .dec (.reg 4) (.reg 4),
   .iszero (.ptr 4) 22,
   .no,                                     -- 25: a penalty pair is selected
   .le (.reg 4) (.reg 2) 31,                -- 26: original pairs
   .dec (.reg 4) (.reg 4),
   .iszero (.ptr 4) 26,
   .emit (.reg 4),
   .jump 26,
   .yes] ++ body                            -- 31

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (body : Program) (sc : Scalars P) {u : Input F P} {x : Ctrl F P}

abbrev step (u : Input F P) := code (program body) sc u

theorem join {σ E O : Type} {c : σ → Op σ E O} {s t z : σ} {m n : Nat}
    (a : Segment c s t m) (b : Segment c t z n) : Segment c s z (n+m) := by
  induction a with
  | stay => exact b
  | go e _ ih => exact .go e (ih b)

structure Counting (u : Input F P) (x : Ctrl F P) (r : Nat) : Prop where
  pc : x.pc = 2
  height : x.index 0 = u.m
  width : x.index 1 = u.g
  zero : x.index 2 = 0
  rest : x.index 3 = r
  count : x.index 4 = u.g + (u.m-r)/2
  next : x.index 5 = 0
  val0 : x.value 0 = 0
  val2 : x.value 2 = 0
  clean : ∀ i, x.field i = 0
  empty : x.result = []
  parity : r % 2 = u.m % 2
  le : r ≤ u.m

theorem beginCount (u : Input F P) :
    ∃ y, Segment (step body sc u) u.start y 2 ∧ Counting u y u.m := by
  let a := idx u.start 1 3 u.m
  let b := idx a 2 4 u.g
  have h₁ : step body sc u u.start = .step a := by
    simp [step, code, program, List.getD, decode, Adr.atReg, Input.start, idx, a]
  have h₂ : step body sc u a = .step b := by
    simp [step, code, program, List.getD, decode, Adr.atReg, Input.start, idx, a, b, ParityMachine.put]
  refine ⟨b, .go h₁ (.go h₂ (.stay _)), rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
         fun _ => rfl, rfl, rfl, Nat.le_refl _⟩
  change u.g = u.g + (u.m-u.m)/2
  omega

theorem nextCount {r : Nat} (h : Counting u x (r+2)) :
    ∃ y, Segment (step body sc u) x y 6 ∧ Counting u y r := by
  let a := jump x 3
  let b := idx a 4 3 (r+1)
  let c := jump b 5
  let d := idx c 6 3 r
  let e := idx d 7 4 (x.index 4+1)
  let f := jump e 2
  have h₁ : step body sc u x = .step a := by
    simp [step, code, program, List.getD, decode, Adr.atReg, h.pc, h.rest, h.zero, a, jump]
  have h₂ : step body sc u a = .step b := by
    simp [step, code, program, List.getD, decode, Adr.atReg, a, jump, b, idx, h.rest]
  have h₃ : step body sc u b = .step c := by
    simp [step, code, program, List.getD, decode, Adr.atReg, b, idx, c, jump,
      a, ParityMachine.put, h.zero]
  have h₄ : step body sc u c = .step d := by
    simp [step, code, program, List.getD, decode, Adr.atReg, c, jump, d, idx, b, ParityMachine.put]
  have h₅ : step body sc u d = .step e := by
    simp [step, code, program, List.getD, decode, Adr.atReg, c, jump, d, idx, a, e, b,
      ParityMachine.put]
  have h₆ : step body sc u e = .step f := by
    simp [step, code, program, List.getD, decode, e, idx, f, jump]
  have := h.le
  have := h.parity
  refine ⟨f, .go h₁ (.go h₂ (.go h₃ (.go h₄ (.go h₅ (.go h₆ (.stay _)))))),
    rfl, h.height, h.width, h.zero, rfl, ?_, h.next, h.val0, h.val2, h.clean,
    h.empty, by omega, by omega⟩
  change x.index 4 + 1 = _
  rw [h.count]
  omega

theorem drain (r : Nat) (h : Counting u x r) :
    ∃ y, Segment (step body sc u) x y (6*(r/2)) ∧ Counting u y (r%2) := by
  induction r using Nat.strongRecOn generalizing x with
  | ind r ih =>
    match r with
    | 0 => exact ⟨x, .stay _, h⟩
    | 1 => exact ⟨x, .stay _, h⟩
    | r+2 =>
      obtain ⟨y,s,hy⟩ := nextCount body sc h
      obtain ⟨z,t,hz⟩ := ih r (by omega) hy
      rw [show 6*((r+2)/2) = 6*(r/2)+6 by omega, show (r+2)%2 = r%2 by omega]
      exact ⟨z,join s t,hz⟩

theorem counted (u : Input F P) :
    ∃ y, Segment (step body sc u) u.start y (6*(u.m/2)+2) ∧ Counting u y (u.m%2) := by
  obtain ⟨x,s,h⟩ := beginCount body sc u
  obtain ⟨y,t,g⟩ := drain body sc _ h
  exact ⟨y,join s t,g⟩

theorem oddWalk (odd : u.m % 2 = 1) : Walk (step body sc u) u.start (4+(6*(u.m/2)+2)) none := by
  obtain ⟨x,s,h⟩ := counted body sc u
  rw [odd] at h
  let a := jump x 3
  let b := idx a 4 3 0
  let c := jump b 8
  have h₁ : step body sc u x = .step a := by
    simp [step, code, program, List.getD, decode, Adr.atReg, h.pc, h.rest, h.zero, a, jump]
  have h₂ : step body sc u a = .step b := by
    simp [step, code, program, List.getD, decode, Adr.atReg, a, jump, b, idx, h.rest]
  have h₃ : step body sc u b = .step c := by
    simp [step, code, program, List.getD, decode, Adr.atReg, b, idx, c, jump, ParityMachine.put]
  have h₄ : step body sc u c = .finish none := by
    simp [step, code, program, List.getD, decode, c, jump]
  exact chain s (.step h₁ (.step h₂ (.step h₃ (.finish h₄))))

def subtotal (u : Input F P) (i : Nat) : P :=
  price (ParityPenalty.magnitude ∘ u.w) ((List.range i).map pair)

omit [Field F] [DecidableEq F] in
theorem nextSubtotal (u : Input F P) (i : Nat) :
    subtotal u (i+1) = subtotal u i + ParityPenalty.magnitude (u.weight i) := by
  unfold subtotal
  rw [List.range_succ, List.map_append, ParityOptimal.price_append]
  simp [price, pair, Input.w]
  grind

structure Reading (u : Input F P) (x : Ctrl F P) (i : Nat) : Prop where
  pc : x.pc = 9
  height : x.index 0 = u.m
  width : x.index 1 = u.g
  zero : x.index 2 = 0
  count : x.index 4 = u.g + u.m/2
  next : x.index 5 = i
  val0 : x.value 0 = subtotal u i
  val2 : x.value 2 = 0
  clean : ∀ j, x.field j = 0
  empty : x.result = []

theorem beginRead (even : u.m % 2 = 0) :
    ∃ y, Segment (step body sc u) u.start y (1+(6*(u.m/2)+2)) ∧ Reading u y 0 := by
  obtain ⟨x,s,h⟩ := counted body sc u
  rw [even] at h
  have e : step body sc u x = .step (jump x 9) := by
    simp [step, code, program, List.getD, decode, Adr.atReg, h.pc, h.rest, jump]
  exact ⟨_,join s (.go e (.stay _)),rfl,h.height,h.width,h.zero,h.count,h.next,
         h.val0,h.val2,h.clean,h.empty⟩

theorem nextRead {i : Nat} (h : Reading u x i) (hi : i < u.g) :
    ∃ y t, Segment (step body sc u) x y t ∧ t ≤ 7 ∧ Reading u y (i+1) := by
  let a := jump x 10
  let b := val a 11 1 (u.weight i)
  have h₁ : step body sc u x = .step a := by
    simp [step, code, program, List.getD, decode, Adr.atReg, h.pc, h.width, h.next,
          Nat.not_le.mpr hi, a, jump]
  have h₂ : step body sc u a = .step b := by
    simp [step, code, program, List.getD, decode, Adr.atReg, a, jump, h.next, hi, b, val]
  have mid : ∃ c t, Segment (step body sc u) b c t ∧ t ≤ 2 ∧ c.pc = 13 ∧
      c.index = x.index ∧ c.field = x.field ∧ c.result = x.result ∧
      c.value 0 = x.value 0 ∧ c.value 2 = 0 ∧
      c.value 1 = ParityPenalty.magnitude (u.weight i) := by
    by_cases hn : 0 ≤ u.weight i
    · have h₃ : step body sc u b = .step (jump b 13) := by
        simp [step, code, program, List.getD, decode, Adr.atReg, a, b, jump, val,
              ParityMachine.put, h.val2, hn]
      exact ⟨_,1,.go h₃ (.stay _),by decide,rfl,rfl,rfl,rfl,rfl,h.val2,(if_pos hn).symm⟩
    · let v := jump b 12
      let c := val v 13 1 (0-u.weight i)
      have h₃ : step body sc u b = .step v := by
        simp [step, code, program, List.getD, decode, Adr.atReg, a, b, jump, val, v,
              ParityMachine.put, h.val2, hn]
      have h₄ : step body sc u v = .step c := by
        simp [step, code, program, List.getD, decode, Adr.atReg, a, b, c, v, jump, val,
              ParityMachine.put, h.val2]
      refine ⟨_,2,.go h₃ (.go h₄ (.stay _)),by decide,rfl,rfl,rfl,rfl,rfl,h.val2,?_⟩
      change 0-u.weight i = _
      rw [ParityPenalty.magnitude, if_neg hn]
      grind
  obtain ⟨c,t,s,ht,hpc,hix,hf,hr,h0,h2,h1⟩ := mid
  let d := val c 14 0 (subtotal u (i+1))
  let e := idx d 15 5 (i+1)
  let f := jump e 9
  have h₅ : step body sc u c = .step d := by
    simp [step, code, program, List.getD, decode, Adr.atReg, hpc, h0, h1, h.val0,
          d, val, nextSubtotal]
  have h₆ : step body sc u d = .step e := by
    simp [step, code, program, List.getD, decode, Adr.atReg, d, val, e, idx, hix, h.next]
  have h₇ : step body sc u e = .step f := by
    simp [step, code, program, List.getD, decode, e, idx, f, jump]
  refine ⟨_,3+t+2, .go h₁ (.go h₂ (join s (.go h₅ (.go h₆ (.go h₇ (.stay _)))))),
    by omega, rfl, ?_, ?_, ?_, ?_, rfl, rfl, h2, ?_, ?_⟩
  · exact (congrFun hix 0).trans h.height
  · exact (congrFun hix 1).trans h.width
  · exact (congrFun hix 2).trans h.zero
  · exact (congrFun hix 4).trans h.count
  · exact fun j => (congrFun hf j).trans (h.clean j)
  · exact hr.trans h.empty

theorem readLoop {i : Nat} (k : Nat) (hk : i+k=u.g) (h : Reading u x i) :
    ∃ y t, Segment (step body sc u) x y t ∧ t ≤ 7*k ∧ Reading u y u.g := by
  induction k generalizing x i with
  | zero =>
    rw [Nat.add_zero] at hk
    subst i
    exact ⟨_,0,.stay _,Nat.le_refl _,h⟩
  | succ k ih =>
    obtain ⟨a,s,d,hs,ha⟩ := nextRead body sc h (by omega)
    obtain ⟨b,t,e,ht,hb⟩ := ih (i:=i+1) (by omega) ha
    exact ⟨_,_,join d e,by omega,hb⟩

/-- Fixed register interface at entry to the search engine. -/
structure Entry (sc : Scalars P) (u : Input F P) (x : Ctrl F P) : Prop where
  pc : x.pc = 32
  height : x.index 0 = u.m
  width : x.index 1 = u.g
  zero : x.index 2 = 0
  count : x.index 4 = u.g + u.m/2
  radius : x.value 0 = ParityPenalty.radius u.G u.w
  zeroW : x.value 2 = 0
  unitW : x.value 3 = sc.unitW
  large : x.value 4 = SinglePortStart.height u sc
  high : x.value 5 = penalty u sc
  low : x.value 6 = -(SinglePortStart.height u sc + SinglePortStart.height u sc)
  clean : ∀ j, x.field j = 0
  empty : x.result = []

theorem setCosts (h : Reading u x u.g) :
    ∃ y, Segment (step body sc u) x y 7 ∧ Entry sc u y := by
  let a := jump x 16
  let b := val a 17 3 sc.unitW
  let c := val b 18 4 (x.value 0+sc.unitW)
  let d := val c 19 5 (c.value 4+c.value 0)
  let e := val d 20 6 (d.value 4+d.value 4)
  let f := val e 21 6 (e.value 2-e.value 6)
  let g := jump f 32
  have h₁ : step body sc u x = .step a := by
    simp [step, code, program, List.getD, decode, Adr.atReg, h.pc, h.width, h.next, a, jump]
  have h₂ : step body sc u a = .step b := by
    simp [step, code, program, List.getD, decode, Adr.atReg, a, b, jump, val]
  have h₃ : step body sc u b = .step c := by
    simp [step, code, program, List.getD, decode, Adr.atReg, a, b, c, jump, val, ParityMachine.put]
  have h₄ : step body sc u c = .step d := by
    simp [step, code, program, List.getD, decode, Adr.atReg, c, d, val]
  have h₅ : step body sc u d = .step e := by
    simp [step, code, program, List.getD, decode, Adr.atReg, d, e, val]
  have h₆ : step body sc u e = .step f := by
    simp [step, code, program, List.getD, decode, Adr.atReg, e, f, val]
  have h₇ : step body sc u f = .step g := by
    simp [step, code, program, List.getD, decode, f, g, val, jump]
  refine ⟨g, .go h₁ (.go h₂ (.go h₃ (.go h₄ (.go h₅ (.go h₆ (.go h₇ (.stay _))))))),
    rfl,h.height,h.width,h.zero,h.count,h.val0,h.val2,rfl,?_,?_,?_,h.clean,h.empty⟩
  · change x.value 0+sc.unitW = _
    rw [h.val0]
    rfl
  · change x.value 0+sc.unitW+x.value 0 = _
    have R : x.value 0 = ParityPenalty.radius u.G u.w := h.val0
    rw [R, penalty]
    grind
  · change x.value 2 - (x.value 0+sc.unitW + (x.value 0+sc.unitW)) = _
    have R : x.value 0 = ParityPenalty.radius u.G u.w := h.val0
    rw [R,h.val2,height]
    grind

theorem startup (even : u.m % 2 = 0) :
    ∃ y t, Segment (step body sc u) u.start y t ∧ t ≤ 6*(u.m/2)+7*u.g+10 ∧ Entry sc u y := by
  obtain ⟨x,s,h⟩ := beginRead body sc even
  obtain ⟨y,t,r,ht,hy⟩ := readLoop body sc u.g (Nat.zero_add _) h
  obtain ⟨z,v,hz⟩ := setCosts body sc hy
  exact ⟨z,_,join s (join r v),by omega,hz⟩

#print axioms oddWalk
#print axioms startup
end PortController

