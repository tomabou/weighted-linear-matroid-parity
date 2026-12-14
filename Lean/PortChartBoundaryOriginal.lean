import PortChartBoundaryPacket

/-! The extended inverse cannot silently carry an original, nonmatched
pair: complete the cofactor to a matching and project its copy fibres. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

open PortChart.Copies

theorem widen (z : Annotated b G) : ParityInstall.Schedule b.beforeRows b.beforeCols
    b.matching (b.tags b.matching) b.newGates := by
  have p:=z.schedule
  refine ⟨p.order,z.plan.fresh,?_,p.key,p.mark,?_,p.cross⟩
  · intro d md e
    have nd:=(List.nodup_append.mp (List.nodup_append.mp z.grid).1).2.2
    exact nd d.col e d.col (List.mem_map.mpr ⟨d,md,rfl⟩) rfl
  exact fun d md=>(ParityAugPrice.on_path z.d z.plan).1 (p.fromRow d md)

theorem inside (z : Annotated b G) (r : x∈b.beforeRows) (c : y∈b.beforeCols) :
    b.installed b.matching x y=b.M x y :=
  (ParityInstall.same (widen z) b.M x r y c).symm

theorem projected (z : Annotated b G) {f : Nat→Nat}
    (h : Pair (b.installed b.matching) (b.X++b.C) (b.Y++b.T) f)
    (mx : x∈b.X) (my : y∈b.Y) (hit : f x=y) : b.matching x=y := by
  let c := ParityInstall.copies z.schedule z.only.1
  have old := ParityAugment.transfer (ParityInstall.same z.schedule b.M) z.only
  have choice : b.C=b.T.map c.row := by
    rw [Proposal.T,List.map_map]
    exact List.map_congr_left (fun p hp=>(z.schedule.key p hp).symm)
  have nd : ((b.X++b.C)++(b.Y++b.T)).Nodup := ParityAugment.disjoint z.plan.labels
  rw [choice] at nd h
  obtain ⟨back,d⟩:=labelled c nd
  have e := d.projected old h (List.mem_append_left _ mx)
  rw [hit,srcC,ite_eq_right (d.notT my),srcR,ite_eq_left mx] at e
  exact (congrArg b.matching e.symm).trans (z.only.1.col y my).2

theorem absent (z : Annotated b G) (w : Packet b M v)
    (r : x∈b.beforeRows) (c : y∈b.beforeCols) (edge : b.M x y≠0)
    (skip : x∈b.X → b.matching x≠y)
    (my : y∈b.target) (mx : x∉b.target) : M y x=0 := by
  have ex:=w.exchange
  obtain ⟨L,l,t⟩:=ex.parts
  have rr : x∈b.X++b.C := (List.mem_append.mp (l.subset
    (List.mem_append_left _ r))).resolve_left (fun e=>mx (t.symm.subset
      (List.mem_append_left _ e)))
  have cc : y∈b.Y++b.T := (List.mem_append.mp (t.subset my)).resolve_left
    (fun e=>(List.nodup_append.mp z.grid).2.2 _ (l.symm.subset
      (List.mem_append_left _ e)) _ (List.mem_append_left _ c) rfl)
  have rx : x∈b.X := (List.mem_append.mp rr).resolve_right (fun e=>
    (List.nodup_append.mp z.sized.1).2.2 x r x e rfl)
  have cy : y∈b.Y := (List.mem_append.mp cc).resolve_right (fun e=>
    (List.nodup_append.mp (List.nodup_append.mp z.grid).2.1).2.2 y c y e rfl)
  apply Classical.byContradiction
  intro nz
  obtain ⟨f,one⟩:=z.installedOnly
  have xy:=forced w.exchange w.basis z.sized.1 w.prod rr cc mx nz
    (by rw [inside z r c]; exact edge) one
  exact skip rx (projected z one.1 rx cy xy)

def amt (b : Proposal F (Lex P)) (v : Nat→Lex P) := moved b.src b.target v

theorem original (z : Annotated b G) (w : Packet b M v)
    (r : x∈b.beforeRows) (c : y∈b.beforeCols) (edge : b.M x y≠0)
    (fee : b.amount x y=b.a x+b.a y) (skip : x∈b.X → b.matching x≠y) :
    ∃ i∈b.target,∃ j∈surround b,j∉b.target ∧
      (i=x ∨ i∉b.src ∧ i≠y ∧ b.installed b.matching x i≠0) ∧
      (j=y ∨ j∈b.src ∧ j≠x ∧ b.installed b.matching j y≠0) ∧ M i j≠0 ∧
      Exact b.zones b.p b.cs v (amt b v) x y i j := by
  have mc : y∈b.beforeCols++b.T := List.mem_append_left _ c
  have nx : y∉b.src := fun e=>(List.nodup_append.mp z.grid).2.2 _ e _ mc rfl
  have nn : ∀k∈b.cs,0≤b.p k := by rw [←z.cs,←z.q];exact z.d.nonneg
  refine PortChart.Boundary.lift w.basis z.sized.1 w.prod nn w.fe (fun _=>active z) w.raw
    (List.mem_append_left _ r) nx mc ?_ ?_ (absent z w r c edge skip)
  · rw [inside z r c]; exact edge
  rw [w.initial _ (List.mem_append_left _ r),w.initial _ (List.mem_append_right _ c)]
  exact fee

#print axioms widen
#print axioms inside
#print axioms projected
#print axioms absent
#print axioms original
end PortChart.Exit.Boundary
