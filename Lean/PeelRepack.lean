import PeelWrite
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Three stable compactions. Copying the degree suffix with the same
index as the row suffix preserves the association of labels and counts. -/
namespace PeelRepack
open PeelCode PeelArray PeelCount PeelBoard PeelShift
variable {e : Scope} {p q d a h i j : Nat} {S T : List Nat} {x : State}

def cmd := shift 15 3 ;;ₘ shift 16 5 ;;ₘ shift 17 9

set_option maxHeartbeats 1800000 in
theorem run (s : Space e p q d a h S T) (b : Active e p q d a (h+2) S T (T.erase j) x)
    {w : Cut e S T i j} (m : Mark p q d w x) :
    ∃ y, Run e cmd x y (18*S.length+18) ∧
      Active e p q d a (h+2) (S.erase i) (T.erase j) (T.erase j) y ∧
      ∀ k, a≤k → y.a k=x.a k := by
  have := s.order
  have := s.same
  have := w.rowLen
  have := w.colLen
  have ls := List.length_erase_of_mem w.iMem
  have lt := List.length_erase_of_mem w.jMem
  obtain ⟨u,f,r,row⟩ := PeelShift.run (e:=e) (i:=15) (j:=3) (by decide) (by decide)
    (by unfold Fits;omega)
    (show Block x.a p (w.l++i::w.r) by rw [←w.row];exact b.rows)
    m.row (by rw [b.r1];omega)
  have cols : Block u.a q T := b.cols.stable r.outer (.inr (by omega))
  obtain ⟨v,g,c,col⟩ := PeelShift.run (e:=e) (i:=16) (j:=5) (by decide) (by decide)
    (by unfold Fits;omega)
    (show Block u.a q (w.b++j::w.c) by rw [←w.col];exact cols)
    ((r.copy _ (by decide) (by decide)).trans m.col)
    (by rw [r.copy _ (by decide) (by decide),b.c1];omega)
  let U := T.erase j
  have cells : Block v.a d (degrees e S U) :=
    (b.cells.stable r.outer (.inr (by omega))).stable c.outer (.inr (by omega))
  have off : Block v.a d (degrees e w.l U ++ degree e i U :: degrees e w.r U) := by
    simp only [degrees] at cells ⊢
    rw [w.row,List.map_append,List.map_cons] at cells
    exact cells
  obtain ⟨y,k,o,deg⟩ := PeelShift.run (e:=e) (i:=17) (j:=9) (by decide) (by decide)
    (by unfold Fits;rw [len,len];omega) off
    (by rw [len,c.copy _ (by decide) (by decide),r.copy _ (by decide) (by decide),m.deg])
    (by rw [len,len,c.copy _ (by decide) (by decide),r.copy _ (by decide) (by decide),b.d1];omega)
  have fixed (k : Nat) (hk : k<18) (l : k≠3) (m : k≠5) (n : k≠9) : y.r k=x.r k :=
    (o.copy _ hk n).trans ((c.copy _ hk m).trans (r.copy _ hk l))
  rw [len] at k
  have top := o.outer
  rw [len,len] at top
  have rowsLeft : Block u.a p (S.erase i) := by rw [w.rowTail];exact row
  have colsLeft : Block v.a q (T.erase j) := by rw [w.colTail];exact col
  have yRows : Block y.a p (S.erase i) :=
    (rowsLeft.stable c.outer (.inl (by omega))).stable top (.inl (by omega))
  have yCols : Block y.a q (T.erase j) := colsLeft.stable top (.inl (by omega))
  have yCount : Block y.a d (degrees e (S.erase i) U) := by
    rw [w.rowTail,degrees,List.map_append];exact deg
  refine ⟨y,(f.seq (g.seq k)).mono (by omega),?_,?_⟩
  · refine ⟨(fixed _ (by decide) (by decide) (by decide) (by decide)).trans b.r0,?_,
      (fixed _ (by decide) (by decide) (by decide) (by decide)).trans b.c0,?_,
      (fixed _ (by decide) (by decide) (by decide) (by decide)).trans b.first,
      (fixed _ (by decide) (by decide) (by decide) (by decide)).trans b.next,
      (fixed _ (by decide) (by decide) (by decide) (by decide)).trans b.d0,?_,
      (fixed _ (by decide) (by decide) (by decide) (by decide)).trans b.one,yRows,yCols,yCount⟩
    · rw [o.copy _ (by decide) (by decide),c.copy _ (by decide) (by decide),r.endAt,b.r1];omega
    · rw [o.copy _ (by decide) (by decide),c.endAt,r.copy _ (by decide) (by decide),b.c1];omega
    rw [o.endAt,c.copy _ (by decide) (by decide),r.copy _ (by decide) (by decide),b.d1];omega
  intro i hi
  rw [top _ (.inr (by omega)),c.outer _ (.inr (by omega)),r.outer _ (.inr (by omega))]

def step := PeelWrite.cmd ;;ₘ cmd

theorem stepRun (s : Space e p q d a h S T) (b : Active e p q d a h S T T x)
    (w : Cut e S T i j) :
    ∃ y, Run e step x y (36*S.length+39) ∧
      Active e p q d a (h+2) (S.erase i) (T.erase j) (T.erase j) y ∧
      PeelWrite.Posted a h i j x y := by
  obtain ⟨z,f,o,m,v⟩ := PeelWrite.run s b w
  obtain ⟨y,g,k,p⟩ := run s o m
  exact ⟨y,(f.seq g).mono (by omega),k,v.keep s.head p⟩

#print axioms run
#print axioms stepRun
end PeelRepack
