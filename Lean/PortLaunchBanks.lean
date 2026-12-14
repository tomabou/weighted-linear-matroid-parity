import PortLaunchInk

/-! Ordinary pairs occupy the same side. A launch pair is either
entirely nonbasic (consumed) or has even endpoint basic (residual). -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortPivot
  PortController
open TensorBlocks (Table)
open ParityPriceDigits (count)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {t : Table} {x y z : Ctrl F P} {i j : Nat}

def rowBit := block (write 21 20)
def colBit := block (write 20 21)
def padBit := block (write 20 20)

def ordinaryPair := equal 22 14 (rowBit ;;ₚ rowBit) (colBit ;;ₚ colBit) ;;ₚ block [.inc 22]
def launchPair := equal 22 15 colBit (equal 22 16 colBit rowBit) ;;ₚ colBit ;;ₚ block [.inc 22]
def banks := loop (.le 13 22) ordinaryPair ;;ₚ block [.lit 22 0] ;;ₚ
  loop (.le 12 22) launchPair ;;ₚ loop (.le 11 23) padBit

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem side (D : Job F P) (small : i < span D.u) :
    i ∈ (phase2 D.u D.d).N ↔ i ∉ (phase2 D.u D.d).B := by
  have p := partition D
  have dis := (List.nodup_append.mp (p.nodup_iff.mp List.nodup_range)).2.2
  exact ⟨fun a b => dis _ b _ a rfl,fun n =>
    (List.mem_append.mp (p.mem_iff.mp (List.mem_range.mpr small))).resolve_left n⟩

theorem Ink.basic (a : Ink t D x i j y) (small : i < span D.u) (b : i ∈ (phase2 D.u D.d).B) :
    ∃ z, Runs D.sc D.u rowBit y z 5 ∧ Ink t D x (i+1) j z := by
  refine ⟨_,straight _ _ _ (PortLaunch.write 21 20),a.write (r:=21) (c:=20) (by decide) (Nat.lt_of_lt_of_le small D.dim) ?_ ?_⟩
  · rw [a.one];exact iff_of_true (by decide) b
  rw [a.zero,side D small]
  exact iff_of_false (by decide) (fun e => e b)

theorem Ink.nonbasic (a : Ink t D x i j y) (small : i < span D.u) (b : i ∉ (phase2 D.u D.d).B) :
    ∃ z, Runs D.sc D.u colBit y z 5 ∧ Ink t D x (i+1) j z := by
  refine ⟨_,straight _ _ _ (PortLaunch.write 20 21),a.write (r:=20) (c:=21) (by decide) (Nat.lt_of_lt_of_le small D.dim) ?_ ?_⟩
  · rw [a.zero];exact iff_of_false (by decide) b
  rw [a.one,side D small]
  exact iff_of_true (by decide) b

theorem Ink.pad (a : Ink t D x i j y) (endpoints : span D.u ≤ i) (b : i < D.N) :
    ∃ z, Runs D.sc D.u padBit y z 5 ∧ Ink t D x (i+1) j z := by
  have none : i ∉ (phase2 D.u D.d).B ++ (phase2 D.u D.d).N :=
    fun e => Nat.not_lt.mpr endpoints (List.mem_range.mp ((partition D).mem_iff.mpr e))
  refine ⟨_,straight _ _ _ (PortLaunch.write 20 20),a.write (r:=20) (c:=20) (by decide) b ?_ ?_⟩
  · rw [a.zero];exact iff_of_false (by decide) (fun h => none (List.mem_append_left _ h))
  rw [a.zero];exact iff_of_false (by decide) (fun h => none (List.mem_append_right _ h))

theorem Ink.ordinaryPair (a : Ink t D x (2*j) j y) (h : j < count D.u) :
    ∃ z, Runs D.sc D.u PortLaunch.ordinaryPair y z 14 ∧ Ink t D x (2*(j+1)) (j+1) z := by
  have e := totalColumns D.u D.even
  unfold grand at e
  obtain ⟨l,r⟩ := ordinary_member D.even D.offer h
  rw [Nat.mul_succ]
  by_cases b : j = D.d.line
  · obtain ⟨z,p,f⟩ := a.basic (by omega) (l.mpr b)
    obtain ⟨w,q,g⟩ := f.basic (by omega) (r.mpr b)
    have eq : y.index 22 = y.index 14 := by rw [a.label,a.line,b]
    exact ⟨_,((Runs.eq eq (p.seq q) _).seq (straight _ _ _ [.inc 22])).mono (by decide),g.inc⟩
  obtain ⟨z,p,f⟩ := a.nonbasic (by omega) (fun k => b (l.mp k))
  obtain ⟨w,q,g⟩ := f.nonbasic (by omega) (fun k => b (r.mp k))
  have ne : y.index 22 ≠ y.index 14 := by rw [a.label,a.line];exact b
  exact ⟨_,(Runs.ne ne (p.seq q) _).seq (straight _ _ _ [.inc 22]),g.inc⟩

theorem Ink.launchPair (a : Ink t D x (2*(count D.u+j)) j y) (h : j < D.u.m) :
    ∃ z, Runs D.sc D.u PortLaunch.launchPair y z 17 ∧ Ink t D x (2*(count D.u+(j+1))) (j+1) z := by
  have e := totalColumns D.u D.even
  have b : count D.u+j < grand D.u := Nat.add_lt_add_left h _
  obtain ⟨r,l⟩ := high D b (Nat.le_add_right ..)
  rw [Nat.add_sub_cancel_left] at l
  unfold B at l r
  have step : ∃ z, Runs D.sc D.u (equal 22 15 colBit (equal 22 16 colBit rowBit)) y z 11 ∧
      Ink t D x (2*(count D.u+j)+1) j z := by
    by_cases b : y.index 22 = y.index 15
    · have q : j=D.d.top := by rw [a.label,a.top] at b;exact b
      obtain ⟨z,p,f⟩ := a.nonbasic (by omega) (fun k => (l.mp k).2 q)
      exact ⟨_,(Runs.eq b p _).mono (by decide),f⟩
    by_cases d : y.index 22 = y.index 16
    · have q : j=D.d.mate := by rw [a.label,a.mate] at d;exact d
      obtain ⟨z,p,f⟩ := a.nonbasic (by omega) (fun k => (l.mp k).1 q)
      exact ⟨_,(Runs.ne b (Runs.eq d p _) _).mono (by decide),f⟩
    have ne : j≠D.d.mate ∧ j≠D.d.top := by rw [a.label,a.top] at b;rw [a.label,a.mate] at d;exact ⟨d,b⟩
    obtain ⟨z,p,f⟩ := a.basic (by omega) (l.mpr ne)
    exact ⟨_,Runs.ne b (Runs.ne d p _) _,f⟩
  obtain ⟨z,p,f⟩ := step
  obtain ⟨w,q,g⟩ := f.nonbasic (by omega) r
  rw [show 2*(count D.u+(j+1)) = 2*(count D.u+j)+1+1 by omega]
  exact ⟨_,p.seq (q.seq (straight _ _ _ [.inc 22])),g.inc⟩

#print axioms side
#print axioms Ink.basic
#print axioms Ink.nonbasic
#print axioms Ink.pad
#print axioms Ink.ordinaryPair
#print axioms Ink.launchPair

end PortLaunch
