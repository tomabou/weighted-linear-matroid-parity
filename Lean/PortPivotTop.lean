import PortPivotTests

/-! Descending first-row search on the original columns, with explicit index checks on both raw reads. A zero column pair skips the comparison altogether. -/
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

structure Search (u : Input F P) (x y : Ctrl F P) (j i : Nat) : Prop where
  pc : y.pc=206
  market : Market u x y j
  row : y.index 34 = i

structure Saved (u : Input F P) (x y : Ctrl F P) (j a : Nat) : Prop where
  market : Market u x y j
  row : y.index 34 = a
  left : y.field (floor u) = X u j a
  right : y.field (floor u+1) = Y u j a

omit [Field F] [DecidableEq F] [LE P] [IntModule P] [DecidableLE P] in
theorem writeHit {v : F} : (fld y i j v).field j = v := by
  change ParityMachine.put _ j v j = _
  rw [ParityMachine.put,ite_eq_left rfl]

omit [Field F] [DecidableEq F] [LE P] [IntModule P] [DecidableLE P] in
theorem writeMiss {v : F} (ne : a ≠ j) : (fld y i j v).field a = y.field a := by
  change ParityMachine.put _ j v a = _
  rw [ParityMachine.put,ite_eq_right ne]

theorem inputStep (s : Before u x y j) (hj : j < u.g) :
    ∃ z, Segment (live tail sc u) y z 3 ∧ Search u x z j u.m := by
  have h : j < count u := by unfold count;omega
  obtain ⟨h1,h2⟩ := dispatch tail sc s h
  rw [ite_eq_right (by omega)] at h2
  let z := idx (jump y 205) 206 34 (y.index 0)
  have h3 : live tail sc u (jump y 205) = .step z := by
    rw [pc tail sc (n:=13) (y:=jump y 205) rfl];rfl
  have m : Market u x y j := ⟨s.ptr.actual hj,s.old⟩
  have k : Market u x (jump y 205) j := m.move
  exact ⟨_,.go h1 (.go h2 (.go h3 (.stay _))),rfl,k.edit (by decide),s.ptr.keep.rows⟩

omit [DecidableEq F] [LE P] [IntModule P] [DecidableLE P] in
theorem raw (hi : i < u.m) (hj : j < u.g) :
    X u j i = u.a i (2*j) ∧ Y u j i = u.a i (2*j+1) := by
  unfold X Y matrix Input.n
  rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left (by omega),ite_eq_left (by omega)]
  exact ⟨rfl,rfl⟩

theorem topStep (s : Search u x y j (i+1)) (hi : i < u.m) (hj : j < u.g) :
    ∃ z, Segment (live tail sc u) y z 6 ∧
      ((Live u j i ∧ z.pc=213 ∧ Saved u x z j i) ∨ (¬Live u j i ∧ Search u x z j i)) := by
  have p := s.market.ptr
  have k := p.keep
  have cap : 2*j+1 < u.n := by unfold Input.n;omega
  let r1 := jump y 207
  let r2 := idx r1 208 34 i
  let r3 := fld r2 209 (floor u) (X u j i)
  let r4 := fld r3 210 (floor u+1) (Y u j i)
  have h1 : live tail sc u y = .step r1 := by
    rw [pc tail sc (n:=14) s.pc]
    change Op.step (if y.index 34 ≤ y.index 2 then jump y 243 else jump y (y.pc+1)) = _
    rw [k.zero,s.row,s.pc,ite_eq_right (by omega)]
  have h2 : live tail sc u r1 = .step r2 := by
    rw [pc tail sc (n:=15) (y:=r1) rfl]
    change Op.step (idx r1 208 34 (y.index 34 - 1)) = _
    rw [s.row,Nat.add_sub_cancel]
  have h3 : live tail sc u r2 = .step r3 := by
    rw [pc tail sc (n:=16) (y:=r2) rfl]
    change (if i < u.m ∧ y.index 26 < u.n then
      Op.step (fld r2 209 (y.index 6) (u.a i (y.index 26))) else .abort) = _
    rw [p.left,k.s0,ite_eq_left ⟨hi,by omega⟩,←(raw hi hj).1]
  have h4 : live tail sc u r3 = .step r4 := by
    rw [pc tail sc (n:=17) (y:=r3) rfl]
    change (if i < u.m ∧ y.index 27 < u.n then
      Op.step (fld r3 210 (y.index 20) (u.a i (y.index 27))) else .abort) = _
    rw [p.right,k.s1,ite_eq_left ⟨hi,cap⟩,←(raw hi hj).2]
  have m1 : Market u x r1 j := s.market.move
  have m2 : Market u x r2 j := m1.edit (by decide)
  have m3 : Market u x r3 j := m2.write (by omega)
  have m4 : Market u x r4 j := m3.write (by omega)
  have lx : r4.field (floor u) = X u j i := by
    change ParityMachine.put r3.field (floor u+1) (Y u j i) (floor u) = _
    rw [ParityMachine.put,ite_eq_right (by omega)];exact writeHit
  have ly : r4.field (floor u+1) = Y u j i := writeHit
  have h5 : live tail sc u r4 = .step
      (if X u j i = 0 then jump r4 212 else jump r4 211) := by
    rw [pc tail sc (n:=18) (y:=r4) rfl]
    change Op.step (if r4.field (y.index 6) = 0 then jump r4 212 else jump r4 211) = _
    rw [k.s0,lx]
  by_cases z : X u j i = 0
  · rw [ite_eq_left z] at h5
    have h6 : live tail sc u (jump r4 212) = .step
        (if Y u j i = 0 then jump r4 206 else jump r4 213) := by
      rw [pc tail sc (n:=20) (y:=jump r4 212) rfl]
      change Op.step (if r4.field (y.index 20)=0 then jump r4 206 else jump r4 213) = _
      rw [k.s1,ly]
    by_cases w : Y u j i = 0
    · rw [ite_eq_left w] at h6
      exact ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.stay _)))))),.inr ⟨by unfold Live;grind,rfl,m4.move,rfl⟩⟩
    · rw [ite_eq_right w] at h6
      exact ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.stay _)))))),.inl ⟨.inr w,rfl,m4.move,rfl,lx,ly⟩⟩
  · rw [ite_eq_right z] at h5
    have h6 : live tail sc u (jump r4 211) = .step (jump r4 213) := by
      rw [pc tail sc (n:=19) (y:=jump r4 211) rfl];rfl
    exact ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.stay _)))))),.inl ⟨.inl z,rfl,m4.move,rfl,lx,ly⟩⟩

theorem topScan (s : Search u x y j i) (hi : i ≤ u.m) (hj : j < u.g)
    (off : ∀ k < u.m, i ≤ k → ¬Live u j k) :
    ∃ z t, Segment (live tail sc u) y z t ∧ t ≤ 6*i+1 ∧
      (After u x z j ∨ ∃ a, Top u j a ∧ z.pc=213 ∧ Saved u x z j a) := by
  induction i generalizing y with
  | zero =>
    have e : live tail sc u y = .step (jump y 243) := by
      rw [pc tail sc (n:=14) s.pc]
      change Op.step (if y.index 34 ≤ y.index 2 then jump y 243 else jump y (y.pc+1)) = _
      rw [s.row,s.market.ptr.keep.zero,ite_eq_left (by decide)]
    have h := s.market.old.skip (fun a _ m => off _ m.row (Nat.zero_le a) (liveL m.nz))
    exact ⟨_,1,.go e (.stay _),by decide,.inl ⟨rfl,s.market.ptr.move,h.same rfl rfl⟩⟩
  | succ i ih =>
    obtain ⟨z,p,⟨nz,hz,s'⟩|⟨nz,s'⟩⟩ := topStep tail sc s hi hj
    · have t : Top u j i := ⟨hi,nz,fun k hk l => by
        have n : ¬i+1 ≤ k := fun h => off _ hk h l
        omega⟩
      exact ⟨_,_,p,by omega,.inr ⟨i,t,hz,s'⟩⟩
    · have off' (k : Nat) (hk : k < u.m) (le : i ≤ k) : ¬ Live u j k := by
        by_cases e : i=k
        · exact e ▸ nz
        · exact off _ hk (by omega)
      obtain ⟨z',t,q,ht,h⟩ := ih s' (by omega) off'
      exact ⟨_,_,join p q,by omega,h⟩

end PortPivot

