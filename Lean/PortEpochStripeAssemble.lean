import PortEpochStripeBand

namespace PortStrips.Restart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank)
open PeelArray (Block)
open PortGauge.Form (Raw)
open PortChart.Replay (many manyRun hop Untouched)
open PortController (span)
open PortEpoch.Physical.Reader (shift)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k r N n A B T R g q p X Y V d : Nat} {xs ys zs : List Nat} {a : Desk F P}

open PortChart.Exit (Vault Books graph)

theorem readSides
    (front : ∀i∈xs, i<span u) (back : ∀i∈ys, span u≤i) :
    (xs++ys).filter (selected u false)=xs ∧ (xs++ys).filter (selected u true)=ys := by
  have f:(xs.filter (selected u false))=xs:=by
    apply List.filter_eq_self.mpr
    intro i h;have m:=front i h; simp [selected,Nat.not_le.mpr m]
  have b:(ys.filter (selected u true))=ys:=by
    apply List.filter_eq_self.mpr
    intro i h;have m:=back i h; simp [selected,m]
  have n:xs.filter (selected u true)=[]:=by
    apply List.filter_eq_nil_iff.mpr
    intro i h;have m:=front i h; simp [selected,Nat.not_le.mpr m]
  have q:ys.filter (selected u false)=[]:=by
    apply List.filter_eq_nil_iff.mpr
    intro i h;have m:=back i h; simp [selected,m]
  simp only [List.filter_append,n,q,b,f,List.nil_append,List.append_nil,and_self]

theorem split {g : Shelf F} {w : Books P}
    (c : Vault sc u g w) (even : u.m%2=0) :
    (g.rows.filter (selected u false)=g.B ∧ g.rows.filter (selected u true)=g.D) ∧
    (g.cols.filter (selected u false)=g.N ∧ g.cols.filter (selected u true)=g.E) := by
  have h:=c.grounded.part
  rw [graph,PortController.fullLabels u even] at h
  have nd:=(ParityLayout.grouping g.B g.N g.D g.E).nodup_iff.mp c.grounded.sparse.1
  have real:∀i∈g.B++g.N,i<span u:=fun i p=>List.mem_range.mp (h.symm.subset p)
  have dummy:∀i∈g.D++g.E,span u≤i:=by
    intro i p
    apply Nat.le_of_not_lt
    intro l
    exact (List.nodup_append.mp nd).2.2 i (h.subset (List.mem_range.mpr l)) i p rfl
  exact ⟨readSides (fun i p=>real i (List.mem_append_left _ p))
      (fun i p=>dummy i (List.mem_append_left _ p)),
    readSides (fun i p=>real i (List.mem_append_right _ p))
      (fun i p=>dummy i (List.mem_append_right _ p))⟩

theorem fourRun {w : Books P} (b : Source t u R a X Y V x) (c : Vault sc u a.shelf w)
    (even : u.m%2=0) :
    ∃ y,Runs sc u four x y (4*bandFee (physical u.n)) ∧
      Frame u.n R x y ∧ Board t u R a y := by
  obtain ⟨q,h⟩:=split c even
  obtain ⟨x₀,r₀,f₀,B₀⟩:=b.rowsRun (fake:=false) sc (show 0<4 by decide)
  have b₀:=b.next f₀
  obtain ⟨x₁,r₁,f₁,D₁⟩:=b₀.rowsRun (fake:=true) sc (show 1<4 by decide)
  have b₁:=b₀.next f₁
  obtain ⟨x₂,r₂,f₂,N₂⟩:=b₁.colsRun (fake:=false) sc (show 2<4 by decide)
  have b₂:=b₁.next f₂
  obtain ⟨x₃,r₃,f₃,E₃⟩:=b₂.colsRun (fake:=true) sc (show 3<4 by decide)
  rw [q.1] at B₀
  rw [q.2] at D₁
  rw [h.1] at N₂
  rw [h.2] at E₃
  have b₁':=f₁.other _ _ (by decide) (by decide) B₀
  have b₂':=f₂.other _ _ (by decide) (by decide) b₁'
  have b₃':=f₃.other _ _ (by decide) (by decide) b₂'
  have d₂':=f₂.other _ _ (by decide) (by decide) D₁
  have d₃':=f₃.other _ _ (by decide) (by decide) d₂'
  have n₃':=f₃.other _ _ (by decide) (by decide) N₂
  exact ⟨_,(r₀.seq (r₁.seq (r₂.seq r₃))).mono (by omega),
    f₀.frame.link (f₁.frame.link (f₂.frame.link f₃.frame)),
    ⟨b.setup.pos,b₃'.toStrip,d₃'.toStrip,n₃'.toStrip,E₃.toStrip,d₃'.right,E₃.right⟩⟩

#print axioms fourRun
end PortStrips.Restart

