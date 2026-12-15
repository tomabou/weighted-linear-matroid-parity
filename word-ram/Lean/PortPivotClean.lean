import PortPivotSweep

/-! Final seven instructions restore the six field scratch cells to their exact initial contents. This also restores Fill, not just the live submatrix. -/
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

structure Clean (u : Input F P) (x y z : Ctrl F P) (n : Nat) : Prop where
  keep : Protect u x z
  index : z.index = y.index
  clean : ∀ r < n, z.field (floor u+r) = 0

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Clean.next {pos : Nat} (h : Clean u x y z i) (b : i < 6) :
    Clean u x y (fld z pos (floor u+i) 0) (i+1) := by
  refine ⟨h.keep.write (by omega),h.index,?_⟩
  intro r hr
  by_cases e : r=i
  · subst r;exact writeHit
  · rw [writeMiss (by omega),h.clean r (by omega)]

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Clean.restored (h : Clean u x y z 6) (f : Fill u x.field u.m 0)
    (enough : 6 ≤ span u) : z.field = x.field := by
  funext k
  by_cases outside : k < floor u ∨ floor u+6 ≤ k
  · exact h.keep.field k outside
  have eq : k = floor u+(k-floor u) := by omega
  have zero : x.field (floor u+(k-floor u)) = 0 := by
    change x.field (loc u u.m (k-floor u)) = _
    rw [f _ _ (by omega),ite_eq_right (by omega)]
  exact (congrArg z.field eq).trans ((h.clean _ (by omega)).trans
    (zero.symm.trans (congrArg x.field eq.symm)))

theorem clean (s : Before u x y (count u)) :
    ∃ z, Segment (live tail sc u) y z 7 ∧ z.pc=257 ∧ Clean u x y z 6 := by
  let r1 := jump y 251
  let r2 := fld r1 252 (floor u+0) 0
  let r3 := fld r2 253 (floor u+1) 0
  let r4 := fld r3 254 (floor u+2) 0
  let r5 := fld r4 255 (floor u+3) 0
  let r6 := fld r5 256 (floor u+4) 0
  let r7 := fld r6 257 (floor u+5) 0
  have k := s.ptr.keep
  have h1 : live tail sc u y = .step r1 := by
    rw [pc tail sc (n:=11) s.pc]
    change Op.step (if y.index 4 ≤ y.index 25 then jump y 251 else jump y (y.pc+1)) = _
    rw [k.bound,s.ptr.line,ite_eq_left (Nat.le_refl _)]
  have zero (a : F) : a-a=0 := by grind
  have h2 : live tail sc u r1 = .step r2 := by
    rw [pc tail sc (n:=59) (y:=r1) rfl]
    change Op.step (fld r1 252 (y.index 6) (r1.field (y.index 6) - r1.field (y.index 6))) = _
    rw [k.s0,zero];rfl
  have h3 : live tail sc u r2 = .step r3 := by
    rw [pc tail sc (n:=60) (y:=r2) rfl]
    change Op.step (fld r2 253 (y.index 20) (r2.field (y.index 20) - r2.field (y.index 20))) = _
    rw [k.s1,zero]
  have h4 : live tail sc u r3 = .step r4 := by
    rw [pc tail sc (n:=61) (y:=r3) rfl]
    change Op.step (fld r3 254 (y.index 21) (r3.field (y.index 21) - r3.field (y.index 21))) = _
    rw [k.s2,zero]
  have h5 : live tail sc u r4 = .step r5 := by
    rw [pc tail sc (n:=62) (y:=r4) rfl]
    change Op.step (fld r4 255 (y.index 22) (r4.field (y.index 22) - r4.field (y.index 22))) = _
    rw [k.s3,zero]
  have h6 : live tail sc u r5 = .step r6 := by
    rw [pc tail sc (n:=63) (y:=r5) rfl]
    change Op.step (fld r5 256 (y.index 23) (r5.field (y.index 23) - r5.field (y.index 23))) = _
    rw [k.s4,zero]
  have h7 : live tail sc u r6 = .step r7 := by
    rw [pc tail sc (n:=64) (y:=r6) rfl]
    change Op.step (fld r6 257 (y.index 24) (r6.field (y.index 24) - r6.field (y.index 24))) = _
    rw [k.s5,zero]
  have a1 : Clean u x y r1 0 := ⟨k.move,rfl,by intro i hi;omega⟩
  have a2 : Clean u x y r2 1 := a1.next (by decide)
  have a3 : Clean u x y r3 2 := a2.next (by decide)
  have a4 : Clean u x y r4 3 := a3.next (by decide)
  have a5 : Clean u x y r5 4 := a4.next (by decide)
  have a6 : Clean u x y r6 5 := a5.next (by decide)
  have a7 : Clean u x y r7 6 := a6.next (by decide)
  exact ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.go h7 (.stay _))))))),rfl,a7⟩

end PortPivot

