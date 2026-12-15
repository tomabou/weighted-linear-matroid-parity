import WordFieldPhase
import WordGaugeDeckCtrl
import PortChartGaugeReroll

namespace WordRAM.FieldCPU.Restart
open Lean.Grind ParityCode ForestLine.Executable
open PortChart.Exit PortChart.Exit.Compact PortChart.Exit.Reopen.Gauge.Heritage
open PortChart.Exit.RoundState.Rotor
open WordRelative.Source (after contactAt cycle Reach)
open PortController (span)
open WordRAM.Native.Low32.Flat (fromAxis)
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src logical dense dimensions dense_lt)
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open WordOrbit.Address (axes)
open PortBill (physical)
set_option maxHeartbeats 1250000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]
  [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}

def tray (c : Cursor sc u) := post (src c) (contactAt c).x.routes

theorem compactMatrix (c : Cursor sc u) (i j : Nat) :
    (after c).line.desk.shelf.M i j=(tray c).M (fromAxis c i) (fromAxis c j) := rfl

theorem sameAxes (c : Cursor sc u) : (axes (after c)).length=totalT c :=
  dimensions c

theorem baseAt (c : Cursor sc u) {i j : Nat} (hi : i<totalT c) (hj : j<totalT c) :
    WordField.base (after c).line i j=(tray c).M (logical c i) (logical c j) := by
  have hi' : i<(axes (after c)).length := by rwa [sameAxes]
  have hj' : j<(axes (after c)).length := by rwa [sameAxes]
  unfold WordField.base logical dense WordRAM.Native.Low32.Flat.atAxis
  rw [List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj']
  exact compactMatrix c _ _

def rowPlan (c : Cursor sc u) (i : Nat) : Nat :=
  if i<(after c).line.desk.shelf.rows.length then logical c i else physical u.n

def colPlan (c : Cursor sc u) (j : Nat) : Nat :=
  if (after c).line.desk.shelf.rows.length≤j ∧ j<totalT c then logical c j else physical u.n

private theorem atLeft {xs ys : List Nat} {j : Nat} (hi : j<xs.length)
    (le : j<(xs++ys).length) : (xs++ys)[j]'le∈xs := by
  rw [List.getElem_append_left hi]
  exact List.getElem_mem hi

private theorem atRight {xs ys : List Nat} {j : Nat} (low : xs.length≤j)
    (hi : j<(xs++ys).length) : (xs++ys)[j]'hi∈ys := by
  rw [List.getElem_append_right low]
  exact List.getElem_mem (by rw [List.length_append] at hi;omega)

private theorem kept (c : Cursor sc u) :
    Compact.Keeps (Compact.axis (PortController.span u) (WordRAM.Native.Low32.Flat.baseBook c)) (tray c) := by
  have r:=(cycle c).1.restart
  exact (Compact.Indexed.station r.present.base r.present.even).preserves

theorem rowMembership (c : Cursor sc u) {i : Nat}
    (hi : i<(after c).line.desk.shelf.rows.length) : logical c i∈(tray c).rows := by
  let g:=(after c).line.desk.shelf
  let a:=Compact.axis (PortController.span u) (WordRAM.Native.Low32.Flat.baseBook c)
  have im : i<g.axes.length := by unfold Shelf.axes;rw [List.length_append];exact (show i<g.rows.length from hi).trans_le (Nat.le_add_right _ _)
  have denseEq : dense c i=g.axes[i]'im := by
    unfold dense WordRAM.Native.Low32.Flat.atAxis
    rw [List.getElem?_eq_getElem im]
    rfl
  have h : g.axes[i]'im∈g.rows := atLeft hi im
  have rows : g.rows=(tray c).rows.map a.put := (kept c).rows
  rw [rows] at h
  rw [logical,denseEq]
  exact (a.inverse (L:=(tray c).rows)).mp h

theorem colMembership (c : Cursor sc u) {j : Nat}
    (row : (after c).line.desk.shelf.rows.length≤j) (hj : j<totalT c) : logical c j∈(tray c).cols := by
  let g:=(after c).line.desk.shelf
  let a:=Compact.axis (PortController.span u) (WordRAM.Native.Low32.Flat.baseBook c)
  have im : j<g.axes.length := by change j<(axes (after c)).length; rwa [sameAxes]
  have denseEq : dense c j=g.axes[j]'im := by
    unfold dense WordRAM.Native.Low32.Flat.atAxis
    rw [List.getElem?_eq_getElem im]
    rfl
  have h : g.axes[j]'im∈g.cols := atRight row im
  have cols : g.cols=(tray c).cols.map a.put := (kept c).cols
  rw [cols] at h
  rw [logical,denseEq]
  exact (a.inverse (L:=(tray c).cols)).mp h

theorem logicalFits {T : TensorBlocks.Table} (legal : u.Legal) (re : Reach T sc u (contactAt c).x)
    {j : Nat} (hj : j<totalT c) : logical c j<physical u.n :=
  WordRAM.Native.Low32.Chrono.Tint.Alumni.high legal re (dense_lt hj)

/-- The restart layout is the dense chart indexed by the position of an
axis in the fresh row/column lists, not by its old circuit label. The two
outside sentinels make all non-row/non-column cells actual zeros. -/
theorem reindexBase (c : Cursor sc u) {S : FiveStore.Store F}
    (agree : StencilClipSpec.agrees (tray c).M (FiveStore.eval S) (tray c).rows (tray c).cols)
    (rowOK : ∀i<(after c).line.desk.shelf.rows.length, logical c i∈(tray c).rows)
    (colOK : ∀j,(after c).line.desk.shelf.rows.length≤j → j<totalT c → logical c j∈(tray c).cols)
    (bound : ∀i<totalT c, logical c i<physical u.n)
    (sparse : (after c).line.desk.shelf.Sparse) :
    PortGauge.Reroll.chart S (physical u.n) (rowPlan c) (colPlan c) =
      WordField.base (after c).line := by
  funext i j
  let g:=(after c).line.desk.shelf
  have box : g.Box := sparse.2
  have apart := (List.nodup_append.mp (show (g.rows++g.cols).Nodup from sparse.1)).2.2
  have hh : totalT c=g.rows.length+g.cols.length := by
    rw [←sameAxes c]
    change (g.rows++g.cols).length=_
    exact List.length_append
  by_cases ir : i<g.rows.length
  · by_cases jc : g.rows.length≤j ∧ j<totalT c
    · have it : i<totalT c := by omega
      rw [baseAt c it jc.2]
      have ri : rowPlan c i=logical c i :=
        ite_eq_left (show i<(after c).line.desk.shelf.rows.length from ir)
      have cj : colPlan c j=logical c j :=
        ite_eq_left (show (after c).line.desk.shelf.rows.length≤j ∧ j<totalT c from jc)
      simp only [PortGauge.Reroll.chart,ri,cj]
      rw [PortGauge.Reroll.cell,ite_eq_left ⟨bound _ it,bound _ jc.2⟩]
      exact (agree _ (rowOK _ ir) _ (colOK _ jc.1 jc.2)).symm
    have zero : PortGauge.Reroll.chart S (physical u.n) (rowPlan c) (colPlan c) i j=0 := by
      simp [PortGauge.Reroll.chart,PortGauge.Reroll.cell,colPlan,show ¬((after c).line.desk.shelf.rows.length≤j ∧ j<totalT c) from jc]
    rw [zero]
    by_cases jt : j<totalT c
    · have l : j<g.rows.length := by omega
      have jaxes : j<(axes (after c)).length := by rwa [sameAxes]
      have iaxes : i<(axes (after c)).length := by rw [sameAxes,hh];omega
      have jm : ((axes (after c))[j]'jaxes)∈g.rows := by
        exact atLeft (xs:=g.rows) (ys:=g.cols) l jaxes
      have notCol : ((axes (after c))[j]'jaxes)∉g.cols := by
        intro m
        exact apart _ jm _ m rfl
      unfold WordField.base
      rw [List.getElem?_eq_getElem iaxes,List.getElem?_eq_getElem jaxes]
      exact (Classical.byContradiction (fun nz=>notCol (box _ _ nz).2)).symm
    have jl : (axes (after c)).length≤j := by rw [sameAxes];omega
    unfold WordField.base
    rw [List.getElem?_eq_none jl]
    cases (after c).line.desk.shelf.axes[i]? <;> rfl
  have zero : PortGauge.Reroll.chart S (physical u.n) (rowPlan c) (colPlan c) i j=0 := by
    simp [PortGauge.Reroll.chart,PortGauge.Reroll.cell,rowPlan,show ¬i<(after c).line.desk.shelf.rows.length from ir]
  rw [zero]
  by_cases it:i<totalT c
  · by_cases jt:j<totalT c
    · have iaxes : i<(axes (after c)).length := by rwa [sameAxes]
      have jaxes : j<(axes (after c)).length := by rwa [sameAxes]
      have im : ((axes (after c))[i]'iaxes)∈g.cols := by
        exact atRight (xs:=g.rows) (ys:=g.cols) (by omega) iaxes
      unfold WordField.base
      rw [List.getElem?_eq_getElem iaxes,List.getElem?_eq_getElem jaxes]
      exact (Classical.byContradiction (fun nz=>apart _ ((box _ _ nz).1) _ im rfl)).symm
    have jl : (axes (after c)).length≤j := by rw [sameAxes];omega
    unfold WordField.base
    rw [List.getElem?_eq_none jl]
    cases (after c).line.desk.shelf.axes[i]? <;> rfl
  have il : (axes (after c)).length≤i := by rw [sameAxes];omega
  simp only [WordField.base,List.getElem?_eq_none il]

theorem reindexAtContact {T : TensorBlocks.Table} (legal : u.Legal)
    (re : Reach T sc u (contactAt c).x) {S : FiveStore.Store F}
    (agree : StencilClipSpec.agrees (tray c).M (FiveStore.eval S) (tray c).rows (tray c).cols) :
    PortGauge.Reroll.chart S (physical u.n) (rowPlan c) (colPlan c) =
      WordField.base (after c).line := by
  have r := (cycle c).2.2.2.2.1
  exact reindexBase c agree (fun _ h=>rowMembership c h) (fun _ a b=>colMembership c a b)
    (fun _ h=>logicalFits legal re h) r.state.mounted.st.armed.ready.table.sparse

#print axioms baseAt
#print axioms reindexBase
end WordRAM.FieldCPU.Restart
