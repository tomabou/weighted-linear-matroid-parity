import PortOwnerAwake
import PortChartMotionCap
import PortChartMotionWake
/-! Live owner names preserve the entire owner network, direction/mark API and the exact first-speed minimum, including tie ordering. -/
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


open PortChart.Exit (graph Ports velocity)
open PortPivot (normalized)
open ParityBud (ends)
open ParityEnumerate (best)

theorem AwakeView.liftMark (e : AwakeView a d ms ds) (atK : ds k=some j) :
    j∈a.shelf.axes ∧ d.s.g.block j=k ∧ ms (a.s.g.block j)=some j := by
  obtain ⟨h,g⟩ := e.anchors k j atK
  refine ⟨h,g,?_⟩
  rw [←e.tags j h,g,atK]

theorem AwakeView.network [Field F] [DecidableEq F] (e : AwakeView a d ms ds) (b : Network u a ms w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u))) :
    Network u d ds w := by
  refine ⟨e.shelf.symm ▸ b.layout,⟨?_,?_⟩,b.unique,?_,?_,b.real,b.own,?_⟩
  · rw [e.shelf]
    exact b.loc.scope
  · intro k m i j p q
    exact e.together _ (b.loc.scope k m _ p) _ (b.loc.scope k m _ q) (b.loc.block k m _ _ p q)
  · intro f h
    obtain ⟨x,y,_⟩ := b.realAxes g h
    exact e.together _ x _ y (b.whole f h)
  · intro l h
    obtain ⟨x,y⟩ := b.axes h
    exact e.together _ x _ y (b.inner l h)
  · intro k j h
    obtain ⟨m,q,r⟩ := e.liftMark h
    rw [e.shelf]
    exact ⟨m,q,(b.marks _ _ r).2.2⟩

theorem AwakeView.ports (e : AwakeView a d ms ds) (b : Network u a ms w) (c : Ports a ms w) :
    Ports d ds w := by
  refine ⟨?_,?_,?_⟩
  · intro l h
    rw [e.tags _ (b.axes h).1]
    exact c.cover l h
  · intro k j h
    obtain ⟨m,q,r⟩ := e.liftMark h
    obtain ⟨l,z,p,t⟩ := c.top _ _ r
    refine ⟨l,z,p,?_⟩
    rw [e.shelf,←q]
    intro i mi
    rw [e.same mi m]
    exact t i mi
  · intro k j h
    obtain ⟨m,q,r⟩ := e.liftMark h
    rw [e.shelf,e.candidate,e.roles,←q]
    intro i mi same diff elig
    exact c.sweep _ _ r _ mi ((e.same mi m).mp same) diff elig

theorem AwakeView.falling (e : AwakeView a d ms ds) (b : Network u a ms w) (mk : k∈w.cs) :
    w.falling d ds k=w.falling a ms k := by
  unfold Books.falling
  rw [e.tags _ (b.axes mk).1,e.roles]

variable [IntModule P] {δ : Lex P}

theorem AwakeView.bump (e : AwakeView a d ms ds) (δ : Lex P) :
    AwakeView (a.bump δ) (d.bump δ) ms ds := by
  refine ⟨e.shelf,?_,e.roles,e.side,e.candidate,e.active,e.owns,e.together,e.prev,e.gate,e.tags,e.anchors⟩
  simp only [Desk.bump,Book.bump,ParityGuard.advance,e.roles,e.height]

theorem AwakeView.speed (e : AwakeView a d ms ds) (mi : i∈a.shelf.axes) :
    velocity d ds δ i=velocity a ms δ i := by
  unfold velocity
  rw [e.tags _ mi,e.roles]

theorem AwakeView.price (e : AwakeView a d ms ds) (mi : i∈a.shelf.axes) :
    (w.tick d ds δ).p i=(w.tick a ms δ).p i := by
  simp only [Books.tick,e.speed mi]

theorem AwakeView.charge (e : AwakeView a d ms ds) (b : Network u a ms w) (mk : k∈w.cs) :
    (w.tick d ds δ).q k=(w.tick a ms δ).q k := by
  simp only [Books.tick,e.speed (b.axes mk).1,e.speed (b.axes mk).2]

variable [LE P] [DecidableLE P]

theorem AwakeView.winner (e : AwakeView a d ms ds) (b : Network u a ms w) :
    w.winner d ds=w.winner a ms := by
  suffices aux : ∀xs : List Nat,xs⊆w.cs→best (w.falling d ds) w.q xs=best (w.falling a ms) w.q xs from
    aux w.cs (by exact fun _ p=>p)
  intro xs
  induction xs with
  | nil => exact fun _=>rfl
  | cons i is ih =>
    intro h
    have m := h (List.mem_cons_self (a:=i) (l:=is))
    have t := ih (fun _ z=>h (List.mem_cons_of_mem _ z))
    simp only [best,t,e.falling b m]

theorem AwakeView.cap (e : AwakeView a d ms ds) (b : Network u a ms w) :
    w.cap d ds=w.cap a ms := by
  unfold Books.cap
  rw [e.winner b]

#print axioms AwakeView.network
#print axioms AwakeView.ports
#print axioms AwakeView.charge
#print axioms AwakeView.cap

end PortOwnerView

