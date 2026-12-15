import PortScanStart

/-! Executable lexicographic comparison and update. Both coordinate banks contain weights, not field elements. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


def candidate (x : Ctrl F P) : Lex P := ⟨x.value 11,x.value 12⟩

theorem overwrite (zero : y.value 2 = 0) :
    ∃ z, Segment (execute tail sc u) (jump y 122) z 2 ∧ z.pc = 124 ∧ Same y z ∧
      z.index = y.index ∧ best z = candidate y := by
  let a := jump y 122
  let b := val a 123 9 (y.value 11 + y.value 2)
  let c := val b 124 10 (y.value 12 + y.value 2)
  have h1 : execute tail sc u a = .step b := by rw [fetch tail sc (n:=35) (y:=a) rfl]; rfl
  have h2 : execute tail sc u b = .step c := by rw [fetch tail sc (n:=36) (y:=b) rfl]; rfl
  have s₁ : Same y b := ((Same.refl y).moved (pc:=122)).value (by decide) (by decide)
  refine ⟨_,.go h1 (.go h2 (.stay _)),rfl,s₁.value (by decide) (by decide),rfl,?_⟩
  change Lex.mk (y.value 11 + y.value 2) (y.value 12 + y.value 2) = _
  rw [zero,AddCommMonoid.add_zero,AddCommMonoid.add_zero]
  rfl

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Axis.follow {pc q : Nat} (h : Axis u x y i j pc) (sz : Same y z)
    (iz : z.index = y.index) (pz : z.pc = q) : Axis u x z i j q := by
  refine ⟨⟨pz,h.track.same.trans sz,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> rw [iz]
  · exact h.track.row
  · exact h.track.main
  · exact h.track.aux
  · exact h.field
  · exact h.num
  · exact h.main
  · exact h.aux

theorem makeCandidate (h : Axis u x y i j 115) :
    ∃ z, Segment (execute tail sc u) y z 2 ∧ Axis u x z i j 117 ∧
      best z = best y ∧ candidate z = gap u x i j := by
  let a := val y 116 11 (y.value (y.index 14) - y.value (y.index 12))
  let b := val a 117 12 (a.value (y.index 16) - a.value (y.index 15))
  have h1 : execute tail sc u y = .step a := by
    rw [fetch tail sc (n:=28) h.track.pc]
    change Op.step (val y (y.pc+1) 11 (y.value (y.index 14) - y.value (y.index 12))) = _
    rw [h.track.pc]
  have h2 : execute tail sc u a = .step b := by rw [fetch tail sc (n:=29) (y:=a) rfl]; rfl
  have sa : Same y a := (Same.refl y).value (by decide) (by decide)
  have sb : Same y b := sa.value (by decide) (by decide)
  have sx := h.track.same.trans sa
  refine ⟨b,.go h1 (.go h2 (.stay _)),h.follow sb rfl rfl,rfl,?_⟩
  change Lex.mk (y.value (y.index 14) - y.value (y.index 12))
    (a.value (y.index 16) - a.value (y.index 15)) = _
  rw [h.main,h.track.main,h.aux,h.track.aux,h.track.same.val _ (by unfold slot;omega),
    h.track.same.val _ (by unfold slot;omega),sx.val _ (by unfold slot;omega),sx.val _ (by unfold slot;omega)]
  rfl

variable [Std.IsLinearOrder P]

theorem choose (pc : y.pc = 117) (zero : y.value 2 = 0) :
    ∃ z t, Segment (execute tail sc u) y z t ∧ t ≤ 5 ∧ z.pc = 124 ∧ Same y z ∧
      z.index = y.index ∧ ((best z = candidate y ∧ best z ≤ best y) ∨
        (best z = best y ∧ best y ≤ candidate y)) := by
  have h1 : execute tail sc u y = .step
      (if y.value 11 ≤ y.value 9 then jump y 119 else jump y 118) := by
    rw [fetch tail sc (n:=30) pc]
    change Op.step (if y.value 11 ≤ y.value 9 then jump y 119 else jump y (y.pc+1)) = _
    rw [pc]
  have h2 : execute tail sc u (jump y 118) = .step (jump y 124) := by
    rw [fetch tail sc (n:=31) (y:=jump y 118) rfl]; rfl
  have h3 : execute tail sc u (jump y 119) = .step
      (if y.value 9 ≤ y.value 11 then jump y 121 else jump y 120) := by
    rw [fetch tail sc (n:=32) (y:=jump y 119) rfl]; rfl
  have h4 : execute tail sc u (jump y 120) = .step (jump y 122) := by
    rw [fetch tail sc (n:=33) (y:=jump y 120) rfl]; rfl
  have h5 : execute tail sc u (jump y 121) = .step
      (if y.value 10 ≤ y.value 12 then jump y 124 else jump y 122) := by
    rw [fetch tail sc (n:=34) (y:=jump y 121) rfl]; rfl
  obtain ⟨z,hw,pz,sz,iz,bz⟩ := overwrite tail sc (u:=u) zero
  have keep : Same y (jump y 124) := (Same.refl y).moved
  by_cases cheap : y.value 11 ≤ y.value 9
  · rw [ite_eq_left cheap] at h1
    by_cases tie : y.value 9 ≤ y.value 11
    · rw [ite_eq_left tie] at h3
      by_cases worse : y.value 10 ≤ y.value 12
      · rw [ite_eq_left worse] at h5
        exact ⟨_,3,.go h1 (.go h3 (.go h5 (.stay _))),by decide,rfl,keep,rfl,
          .inr ⟨rfl,tie,fun _ => worse⟩⟩
      · rw [ite_eq_right worse] at h5
        refine ⟨z,5,.go h1 (.go h3 (.go h5 hw)),by decide,pz,sz,iz,.inl ⟨bz,?_⟩⟩
        rw [bz]
        refine ⟨cheap,fun _ => ?_⟩
        change y.value 12 ≤ y.value 10
        exact (Std.IsLinearOrder.le_total _ _).resolve_left worse
    · rw [ite_eq_right tie] at h3
      refine ⟨z,5,.go h1 (.go h3 (.go h4 hw)),by decide,pz,sz,iz,.inl ⟨bz,?_⟩⟩
      rw [bz]
      exact ⟨cheap,fun e => False.elim (tie e)⟩
  · rw [ite_eq_right cheap] at h1
    exact ⟨_,2,.go h1 (.go h2 (.stay _)),by decide,rfl,keep,rfl,
      .inr ⟨rfl,(Std.IsLinearOrder.le_total _ _).resolve_left cheap,fun e => False.elim (cheap e)⟩⟩

theorem improve (start : Begin sc u x) (h : Scan u x y i j 115 j)
    (c : cell u x i j) :
    ∃ z t, Segment (execute tail sc u) y z t ∧ t ≤ 7 ∧ Scan u x z i j 124 (j+1) := by
  obtain ⟨a,p,ha,eq,ea⟩ := makeCandidate tail sc h.axis
  have zero : a.value 2 = 0 := (ha.track.same.val _ (by decide)).trans start.mem.frame.zeroW
  obtain ⟨z,t,q,ht,pz,sz,iz,bz⟩ := choose tail sc (u:=u) ha.track.pc zero
  refine ⟨_,_,join p q,by omega,ha.follow sz iz pz,h.opt.step c.1 c.2.1 ?_⟩
  rw [eq,ea] at bz
  rcases bz with h' | ⟨b,l⟩
  · exact .inl ⟨c.2.2,h'⟩
  · exact .inr ⟨b,fun _ => l⟩

#print axioms choose
#print axioms improve
end PortEvent
