import ForestFreshAt
import ForestDirectLedger

/-! All physical inter-block contacts occur on real exposed sender/receiver labels or usable dormant sites. This is stronger than mere knowledge of the current role or an inequality on the proxy height. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityGuard ParityProjection
open ForestLine (Touch)
open ForestLine.Executable (Desk Book Shelf Clip Cutout Fork Roster Frontline)
open ForestLine.Executable.Desk (Response)
variable {F P : Type} [Field F] {a : Desk F P} {pool : Nat → Roster}
  {i j k r x y d t b : Nat} {c : Cutout}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


def OpenEdges (a : Desk F P) :=
  ∀ i j, Touch a.shelf.M i j → Outside a.s.g i j →
    a.s.candidate i=true ∨ a.s.g.role i=.idle

def Exposed (a : Desk F P) (pool : Nat → Roster) (i : Nat) :=
  a.s.candidate i=true ∨ a.s.g.role i=.idle ∧
    ∀ x∈a.shelf.axes,a.s.g.role x=.idle→a.s.g.block x=a.s.g.block i→(pool x).site i

def Shield (a : Desk F P) (pool : Nat → Roster) :=
  ∀ i j, Touch a.shelf.M i j → Outside a.s.g i j → Exposed a pool i

theorem Shield.openEdges (h : Shield a pool) : OpenEdges a :=
  fun i j hit out => (h i j hit out).imp_right And.left

theorem Shadow (h : OpenEdges a) (hidden : a.s.candidate i=false) (busy : a.s.g.role i≠.idle)
    (out : Outside a.s.g i j) : a.shelf.M i j=0 ∧ a.shelf.M j i=0 := by
  have no : ¬ Touch a.shelf.M i j := fun hit=>
    Bool.false_ne_true (hidden.symm.trans ((h i j hit out).resolve_right busy))
  exact ⟨Classical.byContradiction (fun nz=>no (.inl nz)),
    Classical.byContradiction (fun nz=>no (.inr nz))⟩

namespace Shield
variable (h : Shield a pool)
include h

theorem through {e : Op Nat} (same : a.s.g.block e.d=a.s.g.block e.y)
    (named : a.s.candidate e.y=true) (hit : Touch (perform a.shelf.M e) i j)
    (out : Outside a.s.g i j) : Exposed a pool i := by
  by_cases old : Touch a.shelf.M i j
  · exact h i j old out
  have use (eq : j=e.y) (m : Touch a.shelf.M i e.d) : Exposed a pool i :=
    h i e.d m (fun ex=>out ((ex.trans same).trans (congrArg _ eq.symm)))
  rcases hit with l|r
  · have diff : perform a.shelf.M e i j ≠ a.shelf.M i j := fun eq=>old (.inl (eq ▸ l))
    rcases ForestLine.CutShear.shifted diff with ⟨eq,nz⟩|⟨eq,_⟩
    · exact use eq (.inl nz)
    exact .inl (eq.symm ▸ named)
  have diff : perform a.shelf.M e j i ≠ a.shelf.M j i := fun eq=>old (.inr (eq ▸ r))
  rcases ForestLine.CutShear.shifted diff with ⟨eq,_⟩|⟨eq,nz⟩
  · exact .inl (eq.symm ▸ named)
  exact use eq (.inr nz)

variable [IntModule P] [LE P] {sc : Scalars P}

omit [LE P] in
theorem tick (δ : ParityPrice.Lex P) : Shield (a.bump δ) pool := fun i j hit out=>h i j hit out

theorem scrub (v : a.LiveState sc) (p : a.Direct y r) : Shield (a.scrub y r) pool :=
  fun _ _ hit out=>h.through (e:=a.clearOp y r) (v.book.entrance p.plus p.parent).2
    (v.book.candidate p.plus) hit out

theorem swing (v : a.LiveState sc) (o : a.Oriented) (p : a.s.Turning sc d r) (edge : Touch a.shelf.M r d) : Shield (a.swing d r) pool := by
  intro i j hit out
  have old := h.through (i:=i) (j:=j) (e:=a.operation d r) p.marked.2.symm p.marked.1 hit out
  rcases old with live|⟨idle,screen⟩
  · exact .inl live
  have mi := (Shelf.places (Desk.swingSparse v o p edge) hit).1
  have ext : a.s.g.block i≠a.s.g.block d := (v.idle _ mi idle d p.sends).symm
  exact .inr ⟨(Book.Turning.outside ext).trans idle,
    fun _ m e eq=>screen _ m (Desk.LiveState.swingIdle e).1 eq⟩

theorem wake (v : a.LiveState sc) (m : y∈a.shelf.axes) (target : a.s.g.role y=.idle)
    (x : Nat) : Shield (a.wake (pool y) x y) pool := by
  intro i j hit out
  have old := h i j hit out
  by_cases eq : a.s.g.block i=a.s.g.block y
  · have passive : a.s.candidate i≠true := by
      intro active
      obtain ⟨k,plus,key⟩ := v.active _ active
      exact v.idle _ m target k plus (key.trans eq)
    have site := (old.resolve_left passive).2 y m target eq.symm
    exact .inl ((Desk.Discovery.inside eq).2.1.mpr site)
  have off := Desk.Discovery.off (p:=pool y) (x:=x) eq
  rcases old with live|⟨idle,screen⟩
  · exact .inl (off.2.1.trans live)
  refine .inr ⟨off.1.trans idle,?_⟩
  intro z mz now key
  have ext : a.s.g.block z≠a.s.g.block y := fun e=>eq (key.symm.trans e)
  exact screen z mz ((Desk.Discovery.off (p:=pool y) (x:=x) ext).1.symm.trans now) key

#print axioms through
#print axioms wake
#print axioms swing
end Shield
end PortChart.Exit
