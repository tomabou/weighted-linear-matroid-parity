import PortChartMotionSum

/-! The two forms of an uncontracted pair: a single-side sleeping/awake pair or an opposed-side source with one wholly zero column. These local tests suffice for both signed cost conservation and the remaining internal DF2 case. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

def Silent (a : Desk F P) (y : Nat) : Prop := ∀ j,¬Touch a.shelf.M y j

def Tandem (a : Desk F P) (x y : Nat) : Prop :=
  (a.s.g.pos x=a.s.g.pos y ∧ a.s.g.role x=reverseRole (a.s.g.role y) ∧
    (a.s.prev (a.s.g.block x)≠none ∨ a.s.g.role x=.idle)) ∨
  (a.s.g.pos x≠a.s.g.pos y ∧ a.s.g.role x=.plus ∧ a.s.g.role y=.plus ∧
    a.s.prev (a.s.g.block x)=none ∧ Silent a y)

structure Plain (u : Input F P) (a : Desk F P) (mark : Nat → Option Nat) : Prop where
  root : ∀ i, a.s.g.role i=.plus→a.s.prev (a.s.g.block i)=none→mark (a.s.g.block i)=none
  tiny : ∀i∈a.shelf.axes,mark (a.s.g.block i)=none→∃e∈graph u,
    ∀j∈a.shelf.axes,a.s.g.block j=a.s.g.block i ↔ j=e.1 ∨ j=e.2
  align : ∀e∈graph u,mark (a.s.g.block e.1)=none→Tandem a e.1 e.2

omit [IntModule P] [LE P] [DecidableEq F] [DecidableLE P] in
theorem Plain.avoid (z : Plain u a mark) (v : a.shelf.Sparse) (o : a.Oriented)
    (nz : a.shelf.M i j≠0) (eq : a.s.g.block i=a.s.g.block j) :
    mark (a.s.g.block i)≠none := by
  intro free
  obtain ⟨xi,xj⟩ := v.2 _ _ nz
  have mi : i∈a.shelf.axes := List.mem_append_left _ xi
  have mj : j∈a.shelf.axes := List.mem_append_right _ xj
  obtain ⟨e,m,only⟩ := z.tiny i mi free
  have left := (only i mi).mp rfl
  have right := (only j mj).mp eq.symm
  have hi := o.1 _ xi
  have hj := o.2 _ xj
  have use : mark (a.s.g.block e.1)=none := by
    rcases left with x|x
    · exact x ▸ free
    rcases right with y|y
    · rw [←y,←eq,free]
    grind
  rcases z.align e m use with ⟨same,_⟩|⟨_,_,_,_,dead⟩
  · grind
  have l : i≠e.2 := fun h=>dead _ (.inl (h ▸ nz))
  have r : j≠e.2 := fun h=>dead _ (.inr (h ▸ nz))
  grind

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem rowBit (o : a.Oriented) (mi : i∈a.shelf.axes) :
    i∈a.shelf.rows ↔ a.s.g.pos i=true := by
  refine ⟨o.1 _,?_⟩
  intro pos
  exact (List.mem_append.mp mi).resolve_right (fun m=>Bool.false_ne_true ((o.2 _ m).symm.trans pos))

omit [DecidableEq F] [LE P] [DecidableLE P] in
theorem Tandem.constant (tandem : Tandem a i j) (o : a.Oriented) (mi : i∈a.shelf.axes)
    (mj : j∈a.shelf.axes) (fi : mark (a.s.g.block i)=none) (fj : mark (a.s.g.block j)=none)
    (δ : Lex P) :
    col a.shelf.rows (w.tick a mark δ).p i + col a.shelf.rows (w.tick a mark δ).p j =
      col a.shelf.rows w.p i + col a.shelf.rows w.p j := by
  simp only [col,rowBit o mi,rowBit o mj,Books.tick,velocity,fi,fj]
  rcases tandem with ⟨side,role,_⟩|⟨side,ri,rj,_⟩
  · rw [side,role]
    cases a.s.g.role j <;> simp only [reverseRole,move] <;> split <;> grind
  rw [ri,rj]
  simp only [move]
  split <;> split <;> grind

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Ports.dummy (z : Ports a mark w) (m : mark k=some d) : d∈ends w.ds := by
  obtain ⟨l,v,eq,_⟩ := z.top _ _ m
  exact ParityTight.ends_iff.mpr ⟨w.link l,List.mem_map_of_mem v,eq⟩

omit [LE P] [DecidableLE P] in
theorem Ports.realPair (z : Ports a mark w) (h : Network u a mark w) (p : Plain u a mark)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (o : a.Oriented) (e : Nat × Nat) (m : e∈graph u) (δ : Lex P) :
    col a.shelf.rows (w.tick a mark δ).p e.1 + col a.shelf.rows (w.tick a mark δ).p e.2 =
      col a.shelf.rows w.p e.1 + col a.shelf.rows w.p e.2 := by
  obtain ⟨x,y⟩ := bothEnds m
  have eq := h.whole e m
  cases key : mark (a.s.g.block e.1) with
  | none =>
    exact (p.align e m key).constant o (Desk.realAxis (g.part.mem_iff.mp x))
      (Desk.realAxis (g.part.mem_iff.mp y)) key (eq ▸ key) δ
  | some d =>
    have inD := z.dummy key
    have sep := (List.nodup_append.mp (g.distinct h.layout)).2.2
    have a₁ := sep _ x _ inD
    have a₂ := sep _ y _ inD
    have v₁ : velocity a mark δ e.1=0 := by simp only [velocity,key,ite_eq_right a₁]
    have v₂ : velocity a mark δ e.2=0 := by simp only [velocity,←eq,key,ite_eq_right a₂]
    have f₁ : (w.tick a mark δ).p e.1=w.p e.1 := by rw [Books.tick];dsimp only;rw [v₁];grind
    have f₂ : (w.tick a mark δ).p e.2=w.p e.2 := by rw [Books.tick];dsimp only;rw [v₂];grind
    simp only [col,f₁,f₂]

#print axioms Plain.avoid
#print axioms Ports.realPair
end Exit
end PortChart
