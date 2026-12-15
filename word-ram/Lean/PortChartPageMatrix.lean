import PortChartPagePrior

/-! Symmetric-difference witnesses on the actual signed board. There is no
assumption on a decomposition of the restricted post-exchange matrix. -/
namespace PortChart.Exit.Page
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
open ParityBRUnique (holes)
open ParityBR (Unique)
open ParityLayout ParityBridge PortPivot
variable {V₀ V₁ X Y : List Nat} {z v : Nat}

open ParityShieldTerm (floorCost split_price)

structure Sheet (h : Harvest F P) (k : Nat) (X Y : List Nat) : Prop where
  row : X ⊆ h.board.rows
  col : Y ⊆ h.board.cols
  inner : ∀ i∈X++Y,h.board.zones k i=true
  filled : ∀ i∈h.board.dummyRows++h.board.dummyCols,h.board.zones k i=true → i∈X++Y
  regular : ParityConnectJoin.Regular h.board.table X Y
  price : price h.board.signed (X++Y)=floorCost h.board.zones h.board.p h.board.cs (X++Y)

theorem produce (a : h.Contact sc u) (b : Before a.annotation k V₀ V₁) :
    ∃ X Y, Moved a.annotation k V₀ V₁ X Y ∧ Sheet h k X Y := by
  obtain ⟨X,Y,m,I,F₀,R₀,C₀,Alt,req⟩ := generate b
  obtain ⟨_,f,mat,only,sch,free,T,q,upd,prod,_,_,valid,legal,_⟩ := a.after
  have post := ParityConnectWitness.moved a.annotation.plan mat only sch upd req free
    (prod _) valid legal
  let u' := ParityPivotDual.col h.board.src q
  refine ⟨X,Y,m,req.postRows,req.postCols,?_,?_,?_,?_⟩
  · intro i mi
    rw [←a.annotation.S]
    exact req.contained i mi
  · intro i mi inside
    apply dummies b m i
    · simp only [Proposal.dummyRows,Proposal.dummyCols,List.mem_append] at mi ⊢
      grind
    rw [a.annotation.S]
    exact inside
  · rw [a.annotation.table only prod]
    exact post.1
  have p₀ : ∀i∈X,h.board.signed i = -u' i := by
    intro i mi
    rw [a.annotation.readPrice only upd _ (List.mem_append_left _ (req.postRows mi))]
    exact ite_eq_left (req.postRows mi)
  have p₁ : ∀i∈Y,h.board.signed i = u' i := by
    intro i mi
    rw [a.annotation.readPrice only upd _ (List.mem_append_right _ (req.postCols mi))]
    exact ite_eq_right (fun e=>a.annotation.plan.post _ (req.postCols mi) (List.mem_append_left _ e))
  rw [split_price p₀ p₁,←a.annotation.S,←a.annotation.q,←a.annotation.cs]
  exact post.2

#print axioms produce
end PortChart.Exit.Page
