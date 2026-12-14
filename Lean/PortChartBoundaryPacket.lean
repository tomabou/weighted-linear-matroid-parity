import PortChartBoundaryTight
/-! Actual augmented coordinates, including exchanged but not yet
discarded dummy gates, admit full price transport. -/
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

def surround (b : Proposal F (Lex P)) := b.src ++ (b.beforeCols++b.T)

structure Packet (b : Proposal F (Lex P)) (M : Nat→Nat→F) (v : Nat→Lex P) : Prop where
  basis : Basis (column b.src (b.installed b.matching)) b.src b.target
  exchange : Exchange b.src b.target (b.X++b.C) (b.Y++b.T)
  prod : ∀L,Product b.src b.target L (b.installed b.matching) M
  initial : ∀i∈b.beforeRows++b.beforeCols,v i=b.a i
  final : ∀i∈b.rows++b.cols,moved b.src b.target v i=b.signed i
  normalized : b.table=b.output M
  fe : ParityCopyDual.Good (b.installed b.matching) b.src (b.beforeCols++b.T) b.amount v
  raw : ∀i∈b.target,∀j∈surround b,j∉b.target → M i j≠0 →
    b.amount i j ≤ -col b.src v i + col b.src v j

theorem active (z : Annotated b G) (m : i∈b.target) (out : i∉b.src) :
    i∈b.beforeCols++b.T := by
  have c:= (ParityPeel.split_after z.plan.labels).subset m
  rcases List.mem_append.mp c with e|e
  · exact (out ((ParityPeel.split_before z.plan.labels).symm.subset
      (List.mem_append_left _ e))).elim
  exact z.extendedCut.2.2.2 e

theorem actual (a : h.Contact sc u) : ∃ M v, Packet h.board M v := by
  let b := h.board
  let z := a.annotation
  obtain ⟨_,f,mat,only,sch,full,M,v,upd,prod,_,_,valid,legal,_⟩:=a.after
  obtain ⟨good,zero,ev⟩:=ParityConnectWitness.priced z.plan mat only sch upd
  have l:=ParityPeel.split_before z.plan.labels
  have r:=ParityPeel.split_after z.plan.labels
  have fr:=ParityPeel.outside z.plan.labels
  have ex : Exchange b.src b.target (b.X++b.C) (b.Y++b.T) := ⟨⟨_,l,r⟩,fr⟩
  have sz := (ParityConnectPivot.length ex).mp z.sized.2.2
  have same : b.installed b.matching=b.installed f := b.sameInstallation (z.same only) z.schedule
  refine ⟨M,v,?_,ex,?_,?_,?_,z.table only prod,?_,?_⟩
  · rw [same]
    exact ParityPeel.chart_basis l r z.sized.1 z.sized.2.1 sz fr full
  · rw [same]
    exact prod
  · exact fun i mi=>(upd.1 i mi).trans (congrFun z.price _)
  · intro i mi
    rw [z.readPrice only upd i mi]
    rcases List.mem_append.mp mi with m|m
    · exact (ite_eq_left (List.mem_append_left _ m : i∈b.target)).trans (ite_eq_left m).symm
    have ne : i∉b.target:=z.plan.post _ m
    exact (ite_eq_right ne).trans (ite_eq_right (fun e=>ne (List.mem_append_left _ e))).symm
  · rw [same]
    unfold Proposal.amount
    rw [←z.S,←z.q,←z.cs]
    exact good
  · intro i mi j mj nj ne
    unfold Proposal.amount
    rw [←z.S,←z.q,←z.cs]
    refine ParityPivotDual.pivot (ParityCopyDual.complete z.d v) l r
      z.sized.1 z.sized.2.1 sz fr full (prod (surround b))
      ?_ (.refl _) zero ev mi mj nj ne
    intro x mx y my ny nz
    apply good x mx y _ nz
    rcases List.mem_append.mp my with h₀|h₀
    · exact active z h₀ ny
    exact (List.mem_append.mp h₀).resolve_left ny

#print axioms active
#print axioms actual
end PortChart.Exit.Boundary
