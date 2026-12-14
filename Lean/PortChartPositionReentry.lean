import PortChartFirstRound

/-! Re-entry carries both the price-normal roster and the reusable
position chart of every retained cut, not just the cuts touched by
this augmentation. -/
namespace PortChart.Street.Wheel
open Lean.Grind ForestChain PortChartRebase ParityPrice ParityCode ParityRoute
variable {c : Wheel} {ls : List Nat} {σ τ : Nat→Int} {A : Nat→Prop}

theorem Simple.rename (h : c.Simple A σ i) (eq : ∀l,A l→σ l=τ l) :
    c.Simple A τ i :=
  ⟨fun l m n=>(h.clean l m n).trans (eq l m.1),h.views⟩

theorem Chart.rename (h : c.Chart ls σ A) (eq : ∀l,A l→σ l=τ l)
    (bd : small τ) : c.Chart ls τ A := by
  obtain ⟨k,e,p⟩ := h.origin
  refine ⟨⟨h.rule.active,h.rule.scope,?_,h.rule.blanks,h.rule.sum,h.rule.silent,?_,
    h.rule.binary,h.rule.triangle⟩,⟨k,e,p.key,p.zero,fun e=> (p.safe e).rename eq⟩,?_,bd⟩
  · intro i hi b l nz
    obtain ⟨a,m,v⟩ := h.rule.digits i hi b l nz
    exact ⟨a,m,v.trans (eq l a)⟩
  · intro i hi
    obtain ⟨l,m,t,z⟩ := h.rule.odd i hi
    rw [eq l m.1] at t z
    exact ⟨l,m,t,z⟩
  intro l
  by_cases a : A l
  · rw [←eq l a]
    exact h.span l
  exact .inl (h.rule.silent l a)

theorem Certified.rename [IntModule P] [LE P] {sc : Scalars P} {x : Lex P}
    (h : c.Certified ls σ A sc x) (eq : ∀l,A l→σ l=τ l) :
    c.Certified ls τ A sc x := by
  obtain ⟨i,b,f,p,safe,fee⟩ := h
  exact ⟨i,b,f,⟨p.member,p.external,p.silent,
    fun yes l m ht=>(p.legal yes l m ht).trans (eq l m.1),p.nonempty,p.internal⟩,
    fun e=>(safe e).rename eq,fee⟩
end PortChart.Street.Wheel

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ForestLine.Executable Heritage PortChart.Street
open PortController (grand)
open ParityRoute (small)
open ParityPeelPass
open ForestLine (coeff)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w v : Books P}
  {h : Harvest F P} {Z : Disc} {k : Nat} {g g' : Tray F} {routes : MapBook}

theorem Positioned.kept (old : Positioned sc u g w k Z) (delta : Kept g g' w k) :
    Positioned sc u g' w k Z :=
  ⟨delta.realB.symm ▸ old.fact,fun i on ex=>delta.realB.symm ▸
    old.exposed i on (delta.cover i on ex)⟩

theorem unshifted (a : h.Sound sc u s w) (mk : k∈h.board.old) :
    h.shiftDigits k=fun _=>0 := by
  funext i
  unfold Harvest.shiftDigits
  apply ite_eq_right
  intro e
  obtain ⟨inR,mask⟩ := List.mem_filter.mp e
  have grounded := (a.selectedReal.mp inR).1
  have yes := (a.realZone grounded).symm.trans mask
  exact (sharedSite a mk yes).2
    ((List.mem_append.mp inR).elim
      (fun h=>List.mem_append_left _ (List.mem_append_left _ h))
      (fun h=>List.mem_append_right _ (List.mem_append_left _ h)))

theorem turnZero (Z : Disc) : Z.turn (fun _=>0)=Z := by
  cases Z with
  | mk c p =>
    cases c with
    | mk use own side total =>
      simp only [Disc.turn,Wheel.moved]
      congr
      · funext i b l
        split <;> omega
      · funext l
        omega

theorem inheritedPosition (a : h.Sound sc u s w) (mk : k∈h.board.old)
    (old : Positioned sc u h.front.desk.shelf h.ledger k Z) :
    Positioned sc u (rack h.board) (reserve h.board) k Z := by
  have m : k∈h.board.cs := a.annotation.all.subset (List.mem_append_left _ mk)
  have all : ∀i,Ground u h.ledger k i→coeff h.front.desk.shelf.B i=coeff (rack h.board).B i :=
    fun i p=>(Heritage.sign a mk p.2).symm
  have shape := pointwise a m
  have chart : Z.wheel.Chart (List.range (grand u)) (coeff (rack h.board).B)
      (Ground u (reserve h.board) k) := by
    rw [shape]
    exact old.fact.chart.rename all (smallCoeff _)
  have zero : Z.turn (h.shiftDigits k)=Z := by rw [unshifted a mk,turnZero]
  refine ⟨⟨chart,?_,?_,?_⟩,?_⟩
  · have p := rotateTotal a m old.fact
    rw [zero] at p
    exact p
  · intro j child
    have p := rotateMarked a m old.fact child
    rw [zero] at p
    exact p
  · intro i plain
    have p := rotateSimple a m old.fact plain
    rw [zero] at p
    exact p
  intro i inn ex
  have on : h.ledger.sets k i=true := (sameMask a mk) ▸ inn
  have x := old.exposed i on (exposedBefore a mk inn ex)
  unfold Admits at x ⊢
  rw [shape,stableH a mk on,fixedStart a mk]
  exact x.rename all

def ReentryFit (sc : Scalars P) (u : Input F P) (w : Books P) (routes : MapBook)
    (g : Tray F) (k : Nat) :=
  Settled sc u g w routes k ∧ ∃Z,Positioned sc u g w k Z

theorem reentryStable : Stable w (ReentryFit sc u w routes) := by
  intro g g' k keep st
  obtain ⟨settled,Z,pos⟩ := st
  exact ⟨keep.settled settled,Z,pos.kept keep⟩

theorem reentryRule (a : h.Sound sc u s w) (busy : h.Busy u)
    (entries : ∀k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k)
    (positions : PositionedAll sc u h.front.desk.shelf h.ledger) :
    Rule sc u (reserve h.board) (selector h) (rack h.board)
      (ReentryFit sc u (reserve h.board) (nextRoutes h routes)) := by
  intro g k ks reach v m children
  change k∈(h.board.old++h.board.new).reverse at m
  rcases List.mem_append.mp (List.mem_reverse.mp m) with mk|mk
  · obtain ⟨Z,p⟩ := positions _ (Heritage.label a mk)
    rw [(untouched a mk reach).2]
    exact ⟨inherited a mk (entries _ (Heritage.label a mk)) (oldRoutes a routes mk),
      Z,inheritedPosition a mk p⟩
  obtain ⟨r,choice,pivot,edit⟩ := touches a busy mk reach
  have spec := generated a routes reach choice
  have kids : ∀j,Child (reserve h.board) j k→Settled sc u g (reserve h.board) (nextRoutes h routes) j :=
    fun j child=>(children j child.key child.ne child.below).1
  have same : g.B=h.board.B' := by
    obtain ⟨xs,_,rfl⟩ := reach
    exact (tour a.vault (selector h) xs).realB
  obtain ⟨Z,p⟩ := positions k (a.visitedFee mk).1
  have bw := p.turned a busy mk
  have idle := quietAfter a (a.visitedFee mk).1
  rw [←same] at bw idle
  obtain ⟨loc,cert⟩ := bw.selected v pivot a.phase.even idle kids (inZone a busy mk) spec
  rw [edit]
  have basis := (done v pivot).1.realB
  refine ⟨⟨basis.symm ▸ loc,covered v pivot kids spec⟩,Z.turn (h.shiftDigits k),?_⟩
  refine ⟨by rw [basis];exact bw,?_⟩
  intro i mi exposed
  rw [basis]
  exact cert i (covered v pivot kids spec i mi exposed)

theorem positionedReentry (a : h.Sound sc u s w) (busy : h.Busy u)
    (entries : ∀k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k)
    (positions : PositionedAll sc u h.front.desk.shelf h.ledger) :
    PositionedAll sc u (post h routes) (reserve h.board) := by
  intro k m
  rw [postEq]
  exact (certify a.vault reentryStable (reentryRule a busy entries positions) k m).2

#print axioms inheritedPosition
#print axioms reentryRule
#print axioms positionedReentry
end PortChart.Exit.Reopen.Gauge
