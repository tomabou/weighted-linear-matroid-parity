import PortPivotCode

/-! Initialization, per-line cursor updates, and identity columns in the actual code. No cost model idealizes address operations. -/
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

theorem initialise (s : Found sc u x) :
    ∃ y, Segment (live tail sc u) x y 11 ∧ Before u x y 0 := by
  let r1 := idx x 193 20 (x.index 6+1)
  let r2 := idx r1 194 21 (x.index 6+2)
  let r3 := idx r2 195 22 (x.index 6+3)
  let r4 := idx r3 196 23 (x.index 6+4)
  let r5 := idx r4 197 24 (x.index 6+5)
  let r6 := idx r5 198 25 0
  let r7 := idx r6 199 26 0
  let r8 := idx r7 200 27 1
  let r9 := idx r8 201 28 16
  let r10 := idx r9 202 29 0
  let r11 := idx r10 203 30 (x.index 4)
  have h1 : live tail sc u x = .step r1 := by
    rw [pc tail sc (n:=0) s.pc]
    change Op.step (idx x (x.pc+1) 20 (x.index 6+1)) = _
    rw [s.pc]
  have h2 : live tail sc u r1 = .step r2 := by rw [pc tail sc (n:=1) (y:=r1) rfl]; rfl
  have h3 : live tail sc u r2 = .step r3 := by rw [pc tail sc (n:=2) (y:=r2) rfl]; rfl
  have h4 : live tail sc u r3 = .step r4 := by rw [pc tail sc (n:=3) (y:=r3) rfl]; rfl
  have h5 : live tail sc u r4 = .step r5 := by rw [pc tail sc (n:=4) (y:=r4) rfl]; rfl
  have h6 : live tail sc u r5 = .step r6 := by rw [pc tail sc (n:=5) (y:=r5) rfl]; rfl
  have h7 : live tail sc u r6 = .step r7 := by rw [pc tail sc (n:=6) (y:=r6) rfl]; rfl
  have h8 : live tail sc u r7 = .step r8 := by rw [pc tail sc (n:=7) (y:=r7) rfl]; rfl
  have h9 : live tail sc u r8 = .step r9 := by rw [pc tail sc (n:=8) (y:=r8) rfl]; rfl
  have h10 : live tail sc u r9 = .step r10 := by rw [pc tail sc (n:=9) (y:=r9) rfl]; rfl
  have h11 : live tail sc u r10 = .step r11 := by rw [pc tail sc (n:=10) (y:=r10) rfl]; rfl
  have b := s.input.beginState.mem
  have base : x.index 6 = floor u := b.endPtr
  have h : Protect u x r5 := by
    refine ⟨?_,rfl,fun _ _ => rfl,rfl,b.frame.height,b.frame.width,b.frame.zero,b.frame.count,
      base,?_,?_,?_,?_,?_⟩
    · intro k hk
      simp only [r5,r4,r3,r2,r1,idx,ParityMachine.put,
        ite_eq_right (show k≠24 by omega),ite_eq_right (show k≠23 by omega),ite_eq_right (show k≠22 by omega),
        ite_eq_right (show k≠21 by omega),ite_eq_right (show k≠20 by omega)]
    · exact congrArg (·+1) base
    · exact congrArg (·+2) base
    · exact congrArg (·+3) base
    · exact congrArg (·+4) base
    · exact congrArg (·+5) base
  have p6 : Protect u x r6 := h.edit (by decide)
  have p7 : Protect u x r7 := p6.edit (by decide)
  have p8 : Protect u x r8 := p7.edit (by decide)
  have p9 : Protect u x r9 := p8.edit (by decide)
  have p10 : Protect u x r10 := p9.edit (by decide)
  have p11 : Protect u x r11 := p10.edit (by decide)
  exact ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.go h7 (.go h8 (.go h9 (.go h10 (.go h11 (.stay _))))))))))),rfl,
    ⟨p11,rfl,rfl,rfl,rfl,by change 0=2*(0-u.g);omega⟩,.inl ⟨b.frame.count,fun _ h => by omega⟩⟩

theorem advance (s : After u x y j) :
    ∃ z, Segment (live tail sc u) y z 8 ∧ Before u x z (j+1) := by
  let r1 := idx y 244 25 (y.index 25+1)
  let r2 := idx r1 245 26 (y.index 26+1)
  let r3 := idx r2 246 26 (y.index 26+2)
  let r4 := idx r3 247 27 (y.index 27+1)
  let r5 := idx r4 248 27 (y.index 27+2)
  let r6 := idx r5 249 28 (y.index 28+1)
  let r7 := idx r6 250 28 (y.index 28+2)
  let z := jump r7 203
  have h1 : live tail sc u y = .step r1 := by
    rw [pc tail sc (n:=51) s.pc]
    change Op.step (idx y (y.pc+1) 25 (y.index 25+1)) = _
    rw [s.pc]
  have h2 : live tail sc u r1 = .step r2 := by rw [pc tail sc (n:=52) (y:=r1) rfl]; rfl
  have h3 : live tail sc u r2 = .step r3 := by rw [pc tail sc (n:=53) (y:=r2) rfl]; rfl
  have h4 : live tail sc u r3 = .step r4 := by rw [pc tail sc (n:=54) (y:=r3) rfl]; rfl
  have h5 : live tail sc u r4 = .step r5 := by rw [pc tail sc (n:=55) (y:=r4) rfl]; rfl
  have h6 : live tail sc u r5 = .step r6 := by rw [pc tail sc (n:=56) (y:=r5) rfl]; rfl
  have h7 : live tail sc u r6 = .step r7 := by rw [pc tail sc (n:=57) (y:=r6) rfl]; rfl
  have h8 : live tail sc u r7 = .step z := by rw [pc tail sc (n:=58) (y:=r7) rfl]; rfl
  have p1 : Protect u x r1 := s.ptr.keep.edit (by decide)
  have p2 : Protect u x r2 := p1.edit (by decide)
  have p3 : Protect u x r3 := p2.edit (by decide)
  have p4 : Protect u x r4 := p3.edit (by decide)
  have p5 : Protect u x r5 := p4.edit (by decide)
  have p6 : Protect u x r6 := p5.edit (by decide)
  have p7 : Protect u x r7 := p6.edit (by decide)
  refine ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.go h7 (.go h8 (.stay _)))))))),rfl,
    ⟨p7.move,?_,?_,?_,?_,s.ptr.pad⟩,s.new.same rfl rfl⟩
  · exact congrArg (·+1) s.ptr.line
  · change y.index 26 + 2 = 2*(j+1)
    rw [s.ptr.left];omega
  · change y.index 27 + 2 = 2*(j+1)+1
    rw [s.ptr.right];omega
  · change y.index 28 + 2 = slot (j+1)
    rw [s.ptr.price];unfold slot;omega

theorem dispatch (s : Before u x y j) (hj : j < count u) :
    live tail sc u y = .step (jump y 204) ∧
    live tail sc u (jump y 204) = .step (if u.g ≤ j then jump y 223 else jump y 205) := by
  constructor
  · rw [pc tail sc (n:=11) s.pc]
    change Op.step (if y.index 4 ≤ y.index 25 then jump y 251 else jump y (y.pc+1)) = _
    rw [s.ptr.keep.bound,s.ptr.line,s.pc,ite_eq_right (by omega)]
  · rw [pc tail sc (n:=12) (y:=jump y 204) rfl]
    change Op.step (if y.index 1 ≤ y.index 25 then jump y 223 else jump y 205) = _
    rw [s.ptr.keep.cols,s.ptr.line]

theorem penaltyStep (s : Before u x y j) (hj : j < count u) (pad : u.g ≤ j) :
    ∃ z, Segment (live tail sc u) y z 7 ∧ Compare u x z j := by
  let r1 := jump y 204
  let r2 := jump y 223
  let r3 := idx r2 224 35 (y.index 29)
  let r4 := idx r3 225 34 (y.index 29+1)
  let r5 := idx r4 226 29 (y.index 29+1)
  let r6 := idx r5 227 29 (y.index 29+2)
  let r7 := jump r6 228
  obtain ⟨h1,h2⟩ := dispatch tail sc s hj
  rw [ite_eq_left pad] at h2
  have h3 : live tail sc u r2 = .step r3 := by rw [pc tail sc (n:=31) (y:=r2) rfl]; rfl
  have h4 : live tail sc u r3 = .step r4 := by rw [pc tail sc (n:=32) (y:=r3) rfl]; rfl
  have h5 : live tail sc u r4 = .step r5 := by rw [pc tail sc (n:=33) (y:=r4) rfl]; rfl
  have h6 : live tail sc u r5 = .step r6 := by rw [pc tail sc (n:=34) (y:=r5) rfl]; rfl
  have h7 : live tail sc u r6 = .step r7 := by rw [pc tail sc (n:=35) (y:=r6) rfl]; rfl
  have p1 : Protect u x r1 := s.ptr.keep.move
  have p2 : Protect u x r2 := p1.move
  have p3 : Protect u x r3 := p2.edit (by decide)
  have p4 : Protect u x r4 := p3.edit (by decide)
  have p5 : Protect u x r5 := p4.edit (by decide)
  have p6 : Protect u x r6 := p5.edit (by decide)
  refine ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.go h7 (.stay _))))))),rfl,
    ⟨⟨p6.move,s.ptr.line,s.ptr.left,s.ptr.right,s.ptr.price,?_⟩,s.old.same rfl rfl⟩,?_⟩
  · change y.index 29+2 = 2*(j+1-u.g)
    rw [s.ptr.pad];omega
  · change Offer u j (y.index 29+1) (y.index 29)
    rw [s.ptr.pad]
    exact penaltyOffer u hj pad

end PortPivot

