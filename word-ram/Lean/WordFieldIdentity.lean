import WordFieldMetadata
/-! Identity allocation at the first true search state. The axis order
is generally *not* numerical; it lives on a separate tape. -/
namespace WordRAM.FieldCPU.Gauss
open Lean.Grind Ordinary Native ParityCode ForestLine.Executable
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source
open PortController (span)
open PortPivot (phase2)
open PortChart (Job)
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f : Nat} {D : Job F P} {y : Ctrl F P} {T : TensorBlocks.Table}
  {v : PortChart.Cmd} {L : Layout F P b f} {s : Machine b f}

abbrev initial (T : TensorBlocks.Table) (D : Job F P) (y : Ctrl F P) :=
  initialSheet T D.sc D.u (WordRelative.Source.clean D.u y)
abbrev panel (D : Job F P) := FiveStore.initial (phase2 D.u D.d).M

theorem faces (h : PortWeighted.Started T v D y) :
    let z:=(initial T D y).line.desk
    z.shelf.rows=(phase2 D.u D.d).B ∧ z.shelf.cols=(phase2 D.u D.d).N ∧
    (∀i,z.s.g.block i=i/2) ∧ (∀i,i∈z.shelf.axes ↔ i<PortController.span D.u) ∧
    z.shelf.axes.length=PortController.span D.u := by
  have a:=WordRelative.normalized h
  have shelf:=(PortLaunch.shelfRead a)
  have eq:=PortLaunch.launchedAxes a
  refine ⟨?_,?_,fun _=>rfl,fun i=>eq.2.mem_iff.symm.trans List.mem_range,?_⟩
  · change (PortLaunch.desk D.u D.sc T (WordRelative.trim D y)).shelf.rows=_
    rw [shelf];simp [Shelf.rows]
  · change (PortLaunch.desk D.u D.sc T (WordRelative.trim D y)).shelf.cols=_
    rw [shelf];simp [Shelf.cols]
  exact eq.2.length_eq.symm.trans List.length_range

theorem model (h : PortWeighted.Started T v D y) :
    WordField.Model (initial T D y).line id (PortController.span D.u) (panel D) := by
  refine ⟨⟨fun i m=>((faces h).2.2.2.1 i).mp m,fun _ _ _ _ eq=>eq⟩,?_,?_,.initial _⟩
  · intro i _ j _
    rw [panel,FiveStore.initial_exact]
    exact congrFun (congrFun (PortLaunch.matrixRead (WordRelative.normalized h)) i) j
  intro i j off
  rw [panel,FiveStore.initial_exact]
  apply Decidable.byContradiction
  intro nz
  have := PortLaunch.extent (D:=D) nz
  omega

theorem seen (h : PortWeighted.Started T v D y)
    (mark : L.mark (initial T D y) s id (PortController.span D.u) (panel D))
    (pending : L.pending (initial T D y) s=0) :
    (L.packed D.u).view D.u.n (initial T D y) s := by
  have p : Seen L D.u.n (initial T D y) s id (PortController.span D.u) (panel D) :=
    ⟨mark,model h,pending,FiveBound.width_pos D.positive⟩
  obtain ⟨g,_,_,⟨E,t⟩,_⟩ := WordRelative.Source.valid h
  have room:=WordOrbit.Address.Room.init g t
  have size : (WordOrbit.Address.axes (initial T D y)).length = PortController.span D.u := (faces h).2.2.2.2
  rw [size] at room
  exact ⟨_,_,_,p.pack t room⟩

#print axioms faces
#print axioms model
#print axioms seen
end WordRAM.FieldCPU.Gauss
