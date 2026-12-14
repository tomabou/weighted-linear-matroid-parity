import PeelBoard
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Emit the selected labels into the queue before updating the counts.
The old payload position is preserved even when the degree removal is
the first or last row. -/
namespace PeelWrite
open PeelCode PeelArray PeelCount PeelBoard
variable {e : Scope} {p q d a h i j : Nat} {S T : List Nat} {x y z : State}

def emit : Cmd := .atom (.save 7 0) ;;ₘ .atom (.inc 7) ;;ₘ
  .atom (.save 7 1) ;;ₘ .atom (.inc 7)
def cmd := pick ;;ₘ emit ;;ₘ PeelUpdate.cmd

structure Posted (a h i j : Nat) (x y : State) : Prop where
  prior : ∀ k, a≤k → k<h → y.a k=x.a k
  row : y.a h=i
  col : y.a (h+1)=j

theorem Posted.keep (m : Posted a h i j x y) (lo : a≤h)
    (g : ∀ k, a≤k → z.a k=y.a k) : Posted a h i j x z :=
  ⟨fun _ hk hi => (g _ hk).trans (m.prior _ hk hi),
    (g _ lo).trans m.row,(g _ (by omega)).trans m.col⟩

theorem post (s : Space e p q d a h S T) (b : Active e p q d a h S T T x)
    {w : Cut e S T i j} (m : Mark p q d w x) (ri : x.r 0=i) (cj : x.r 1=j) :
    ∃ y, Run e emit x y 4 ∧ Active e p q d a (h+2) S T T y ∧
      Mark p q d w y ∧ y.r 1=j ∧ Posted a h i j x y := by
  have := s.order
  have := w.rowLen
  let u := x.store (x.r 7) (x.r 0)
  let v := u.set 7 (u.r 7+1)
  let z := v.store (v.r 7) (v.r 1)
  let y := z.set 7 (z.r 7+1)
  have f : Run e emit x y 4 :=
    (Run.save x 7 0 (by rw [b.next];unfold Scope.valid;omega)).seq ((Run.inc e u 7).seq
      ((Run.save v 7 1 (by simp [Scope.valid,v,u,b.next];omega)).seq (Run.inc e z 7)))
  have out : Outside x.a y.a h (h+2) := by
    intro k hk
    simp [y,z,v,u,b.next,show k≠h by omega,show k≠h+1 by omega]
  refine ⟨y,f,⟨b.r0,b.r1,b.c0,b.c1,b.first,by simp [y,z,v,u,b.next],b.d0,b.d1,b.one,
    b.rows.stable out (.inl (by omega)),b.cols.stable out (.inl (by omega)),
    b.cells.stable out (.inl (by rw [len];omega))⟩,⟨m.row,m.col,m.deg⟩,cj,
    fun _ _ l => out _ (.inl l),?_,?_⟩
  · simp [y,z,v,u,b.next,ri]
  simp [y,z,v,u,b.next,cj]

theorem run (s : Space e p q d a h S T) (b : Active e p q d a h S T T x)
    (w : Cut e S T i j) :
    ∃ y, Run e cmd x y (18*S.length+21) ∧ Active e p q d a (h+2) S T (T.erase j) y ∧
      Mark p q d w y ∧ Posted a h i j x y := by
  have := s.order
  obtain ⟨z,g,v,m,r,c,u⟩ := select s b w
  obtain ⟨y,f,l,mp,jc,pair⟩ := post s v m r c
  obtain ⟨t,k,o⟩ := PeelUpdate.run (e:=e) (p:=p) (d:=d)
    (by unfold Fits;omega) (by unfold Fits;omega) (by omega) s.sr (s.sc j w.jMem) w.jMem
    l.rows l.cells l.r0 l.r1 jc l.d0
  have high (i : Nat) (h : i<10 ∨ 14≤i) (e : i≠0) := o.fixed i e (by omega) (by omega) (by omega)
  have op : Posted a h i j x y := ⟨fun _ g k => (pair.prior _ g k).trans (congrFun u _),
    pair.row,pair.col⟩
  refine ⟨t,(g.seq (f.seq k)).mono (by omega),?_,?_,
    op.keep s.head (fun _ _ => o.outside _ (.inr (by omega)))⟩
  · exact ⟨(high _ (by decide) (by decide)).trans l.r0,(high _ (by decide) (by decide)).trans l.r1,
      (high _ (by decide) (by decide)).trans l.c0,(high _ (by decide) (by decide)).trans l.c1,
      (high _ (by decide) (by decide)).trans l.first,(high _ (by decide) (by decide)).trans l.next,
      (high _ (by decide) (by decide)).trans l.d0,(high _ (by decide) (by decide)).trans l.d1,
      (high _ (by decide) (by decide)).trans l.one,
      l.rows.stable o.outside (.inl (by omega)),l.cols.stable o.outside (.inl (by omega)),o.data⟩
  exact ⟨(high _ (by decide) (by decide)).trans mp.row,(high _ (by decide) (by decide)).trans mp.col,
    (high _ (by decide) (by decide)).trans mp.deg⟩

#print axioms post
#print axioms run
end PeelWrite
