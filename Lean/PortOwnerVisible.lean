import PortOwnerFloor
import PortOwnerShape
import BoardAtlasView
/-! Live marker cells encode precisely the leading cabin, including the case of a dormant or backward normal. The proof uses no positivity. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]

theorem cabinBlock (h : Shell u a.shelf w) (net : Network u a ms w)
    (mk : k∈w.cs) (inK : cabin w k i=true) :
    a.s.g.block i=a.s.g.block (w.link k).1 := by
  have inTip:=(h.exclusive mk).2
  have card : ∀x,x=(w.link k).1 ∨ x=(w.link k).2 →
      a.s.g.block x=a.s.g.block (w.link k).1 := by
    intro x eq
    rcases eq with rfl|rfl
    · rfl
    exact (net.inner k mk).symm
  rcases cabin_iff.mp inK with yes|rfl
  · refine (net.loc.block k mk i _ yes inTip).trans (card _ ?_)
    unfold tip
    split <;>simp
  exact card _ (direction w k)

theorem outsideTop (h : Shell u a.shelf w) (net : Network u a ms w)
    (mk : k∈w.cs) (m : ms j=some i)
    (on : i=(w.link k).1 ∨ i=(w.link k).2) :
    i=bud w k ∧ Top w k := by
  have out:=(net.marks j i m).2.2
  have eq : i=bud w k := by
    have diff:=(net.own k mk k mk).mpr rfl
    have off:=out k mk
    unfold bud
    split <;> grind
  refine ⟨eq,mk,?_⟩
  intro l ml sub
  by_cases same : k=l
  · exact same.symm
  have yes:= h.inside mk ml same sub (cabin_iff.mpr (.inr eq))
  exact False.elim (Bool.false_ne_true ((out l ml).symm.trans yes))

theorem visible (h : Shell u a.shelf w) (net : Network u a ms w)
    (pt : Ports a ms w) (mi : i∈a.shelf.axes) :
    ms (a.s.g.block i)=(headKey w i).map (bud w) := by
  cases hit : ms (a.s.g.block i) with
  | some d =>
    obtain ⟨k,m,on,group⟩:=pt.top _ _ hit
    obtain ⟨e,t⟩:=outsideTop h net m hit on
    have yes : cabin w k i=true := by
      by_cases eq : i=d
      · exact cabin_iff.mpr (.inr (eq.trans e))
      exact cabin_iff.mpr (.inl ((group i mi).mpr ⟨rfl,eq⟩))
    rw [(h.headKey_iff).mpr ⟨t,yes⟩]
    exact congrArg some e
  | none =>
    cases eq : headKey w i with
    | none => rfl
    | some k =>
      obtain ⟨t,y⟩:=h.headKey_iff.mp eq
      rw [cabinBlock h net t.1 y] at hit
      obtain ⟨j,q⟩:=pt.cover k t.1
      rw [hit] at q
      contradiction

theorem fallingTop (h : Shell u a.shelf w) (net : Network u a ms w)
    (m : k∈w.cs) (fall : w.falling a ms k=true) : Top w k := by
  obtain ⟨_,p,q,_⟩:=Books.fallRead fall
  exact (outsideTop h net m p q).2

#print axioms visible
#print axioms fallingTop

end PortOwnerView

