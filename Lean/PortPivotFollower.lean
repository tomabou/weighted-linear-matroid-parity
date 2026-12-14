import PortPivotTop

/-! Descending follower test, with actual field arithmetic. A rank-one pair skips the comparison; no division is used, even in characteristic two. -/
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

structure Seek (u : Input F P) (x y : Ctrl F P) (j a i : Nat) : Prop where
  pc : y.pc=214
  keep : Saved u x y j a
  cursor : y.index 35=i

section
omit [DecidableEq F] [DecidableLE P]
variable {k pos : Nat}

theorem Saved.write (s : Saved u x y j a) {v : F} (hk : floor u+2 ≤ k ∧ k < floor u+6) :
    Saved u x (fld y pos k v) j a :=
  ⟨s.market.write (by omega),s.row,(writeMiss (by omega)).trans s.left,
    (writeMiss (by omega)).trans s.right⟩

theorem Saved.next (s : Saved u x y j a) {i : Nat} :
    Saved u x (idx y pos 35 i) j a :=
  ⟨s.market.edit (by decide),s.row,s.left,s.right⟩

theorem Saved.move (s : Saved u x y j a) : Saved u x (jump y pos) j a :=
  ⟨s.market.move,s.row,s.left,s.right⟩

end

theorem beginFollow (s : Saved u x y j a) (pos : y.pc=213) :
    ∃ z, Segment (live tail sc u) y z 1 ∧ Seek u x z j a a := by
  let z := idx y 214 35 (y.index 34)
  have h : live tail sc u y = .step z := by
    rw [pc tail sc (n:=21) pos]
    change Op.step (idx y (y.pc+1) 35 (y.index 34)) = _
    rw [pos]
  exact ⟨_,.go h (.stay _),rfl,s.next,s.row⟩

theorem followStep (s : Seek u x y j a (i+1)) (hi : i < u.m) (hj : j < u.g) :
    ∃ z t, Segment (live tail sc u) y z t ∧ t ≤ 9 ∧
      ((wedge u j a i ≠ 0 ∧ z.pc=228 ∧ Saved u x z j a ∧ z.index 35=i) ∨
       (wedge u j a i = 0 ∧ Seek u x z j a i)) := by
  have p := s.keep.market.ptr
  have k := p.keep
  have cap : 2*j+1 < u.n := by unfold Input.n;omega
  let r1 := jump y 215
  let r2 := idx r1 216 35 i
  let r3 := fld r2 217 (floor u+2) (X u j i)
  let r4 := fld r3 218 (floor u+3) (Y u j i)
  let r5 := fld r4 219 (floor u+4) (X u j a * Y u j i)
  let r6 := fld r5 220 (floor u+5) (Y u j a * X u j i)
  let r7 := fld r6 221 (floor u+4) (wedge u j a i)
  have h1 : live tail sc u y = .step r1 := by
    rw [pc tail sc (n:=22) s.pc]
    change Op.step (if y.index 35 ≤ y.index 2 then jump y 243 else jump y (y.pc+1)) = _
    rw [k.zero,s.cursor,s.pc,ite_eq_right (by omega)]
  have h2 : live tail sc u r1 = .step r2 := by
    rw [pc tail sc (n:=23) (y:=r1) rfl]
    change Op.step (idx r1 216 35 (y.index 35 - 1)) = _
    rw [s.cursor,Nat.add_sub_cancel]
  have h3 : live tail sc u r2 = .step r3 := by
    rw [pc tail sc (n:=24) (y:=r2) rfl]
    change (if i < u.m ∧ y.index 26 < u.n then
      Op.step (fld r2 217 (y.index 21) (u.a i (y.index 26))) else .abort) = _
    rw [p.left,k.s2,ite_eq_left ⟨hi,by omega⟩,←(raw hi hj).1]
  have h4 : live tail sc u r3 = .step r4 := by
    rw [pc tail sc (n:=25) (y:=r3) rfl]
    change (if i < u.m ∧ y.index 27 < u.n then
      Op.step (fld r3 218 (y.index 22) (u.a i (y.index 27))) else .abort) = _
    rw [p.right,k.s3,ite_eq_left ⟨hi,cap⟩,←(raw hi hj).2]
  have s1 : Saved u x r1 j a := s.keep.move
  have s2 : Saved u x r2 j a := s1.next
  have s3 : Saved u x r3 j a := s2.write (by omega)
  have s4 : Saved u x r4 j a := s3.write (by omega)
  have s5 : Saved u x r5 j a := s4.write (by omega)
  have s6 : Saved u x r6 j a := s5.write (by omega)
  have s7 : Saved u x r7 j a := s6.write (by omega)
  have h5 : live tail sc u r4 = .step r5 := by
    rw [pc tail sc (n:=26) (y:=r4) rfl]
    change Op.step (fld r4 219 (y.index 23) (r4.field (y.index 6) * r4.field (y.index 22))) = _
    have l : r4.field (floor u+3) = Y u j i := writeHit
    rw [k.s0,k.s3,k.s4,s4.left,l]
  have h6 : live tail sc u r5 = .step r6 := by
    rw [pc tail sc (n:=27) (y:=r5) rfl]
    change Op.step (fld r5 220 (y.index 24) (r5.field (y.index 20) * r5.field (y.index 21))) = _
    have l : r5.field (floor u+2) = X u j i := by
      unfold r5 r4
      rw [writeMiss (by omega),writeMiss (by omega)]
      exact writeHit
    rw [k.s1,k.s2,k.s5,s5.right,l]
  have h7 : live tail sc u r6 = .step r7 := by
    rw [pc tail sc (n:=28) (y:=r6) rfl]
    change Op.step (fld r6 221 (y.index 23) (r6.field (y.index 23) - r6.field (y.index 24))) = _
    have l : r6.field (floor u+4) = X u j a * Y u j i := by
      unfold r6
      rw [writeMiss (by omega)]
      exact writeHit
    have r : r6.field (floor u+5) = Y u j a * X u j i := writeHit
    rw [k.s4,k.s5,l,r];rfl
  have h8 : live tail sc u r7 = .step
      (if wedge u j a i = 0 then jump r7 214 else jump r7 222) := by
    rw [pc tail sc (n:=29) (y:=r7) rfl]
    change Op.step (if r7.field (y.index 23) = 0 then jump r7 214 else jump r7 222) = _
    have w : r7.field (floor u+4) = wedge u j a i := writeHit
    rw [k.s4,w]
  by_cases h : wedge u j a i = 0
  · rw [ite_eq_left h] at h8
    exact ⟨_,8,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.go h7 (.go h8 (.stay _)))))))),by decide,.inr ⟨h,rfl,s7.move,rfl⟩⟩
  · rw [ite_eq_right h] at h8
    have h9 : live tail sc u (jump r7 222) = .step (jump r7 228) := by
      rw [pc tail sc (n:=30) (y:=jump r7 222) rfl];rfl
    exact ⟨_,9,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.go h7 (.go h8 (.go h9 (.stay _))))))))),by decide,.inl ⟨h,rfl,s7.move,rfl⟩⟩

theorem followScan (s : Seek u x y j a i) (t : Top u j a) (hi : i ≤ a) (hj : j < u.g)
    (off : ∀ k < u.m, i ≤ k → wedge u j a k = 0) :
    ∃ z n, Segment (live tail sc u) y z n ∧ n ≤ 9*i+1 ∧
      (After u x z j ∨ Compare u x z j) := by
  induction i generalizing y with
  | zero =>
    have e : live tail sc u y = .step (jump y 243) := by
      rw [pc tail sc (n:=22) s.pc]
      change Op.step (if y.index 35 ≤ y.index 2 then jump y 243 else jump y (y.pc+1)) = _
      rw [s.cursor,s.keep.market.ptr.keep.zero,ite_eq_left (by decide)]
    have bad : ∀ a b, ¬Minor u j a b := by
      intro r s m
      rcases plucker t.live m.nz with nz|nz
      · exact nz (off _ m.row (Nat.zero_le _))
      · exact nz (off _ m.col (Nat.zero_le _))
    have h := s.keep.market.old.skip bad
    exact ⟨_,1,.go e (.stay _),by decide,.inl ⟨rfl,s.keep.market.ptr.move,h.same rfl rfl⟩⟩
  | succ i ih =>
    have l : i < u.m := by have := t.row;omega
    obtain ⟨z,n,p,hn,⟨nz,hz,s',k⟩|⟨nz,s'⟩⟩ := followStep tail sc s l hj
    · have o : Offer u j a i := ⟨⟨by unfold count;omega,t.row,l,nz⟩,t,fun k hk n => by
        have no : ¬i+1 ≤ k := fun le => n (off _ hk le)
        omega⟩
      exact ⟨_,_,p,by omega,.inr ⟨hz,s'.market,by rw [s'.row,k];exact o⟩⟩
    · have off' (k : Nat) (hk : k < u.m) (le : i ≤ k) : wedge u j a k = 0 := by
        by_cases h : i=k
        · exact h ▸ nz
        · exact off _ hk (by omega)
      obtain ⟨z',v,q,hv,h⟩ := ih s' (by omega) off'
      exact ⟨_,_,join p q,by omega,h⟩

end PortPivot

