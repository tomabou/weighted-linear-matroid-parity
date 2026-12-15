import BoardRoute
import BoardPairSelected
import RebuildMachine
/-!
An old internal matching edge between distinct uncovered units remains
an actual tight row/column contact after deleting the paid bud-tip pair.
This uses the upstream GateRule, not cancellation heuristics.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder RebuildGraftDual RebuildDropDual RebuildMachine BoardWalk
open ForestLine (Touch)
open RebuildMove (bud tip)
open ParityShieldPort (depth)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}

structure ParentReady (b : RebuildLive.State F (Lex P)) (k : Nat) : Prop where
  coherent : Coherent b.w b.cs
  latch : Seal b k
  guards : RebuildGateGeometry.GateRule b.w b.M k

theorem ParentReady.ofHealthy (h : Healthy b) (mk : k ∈ b.w.keys) : ParentReady b k :=
  ⟨h.coherent,RebuildGateGeometry.guarded mk h.guards,h.guards k mk⟩

structure Inside (q : Tiles) (G : ParityBR.Graph Nat)
    (b : RebuildLive.State F (Lex P)) (k g : Nat) : Prop where
  layout : q.Layout G
  gate : q.g = g
  stop : q.t = tip b.w k
  reach : ∀ i ∈ q.cells, i ∈ b.w.panel ∧ b.w.S k i = true
  tie : ∀ i j, G.edge i j → Touch b.M i j ∧
    b.p.a i + b.p.a j = sep b.w.S b.p.q b.cs i j
  split : ∀ l ∈ b.cs, ∀ i ∈ q.cells, ∀ j ∈ q.cells,
    b.w.S l i = true → b.w.S l j = true → q.key i = q.key j ∨ b.p.q l = 0

omit [LE P] in
theorem Inside.exit (u : Inside q G b k g) : TipEdge b k g (q.mate q.t) := by
  have v := u.layout
  rw [u.stop]
  apply matched u.tie v.matching
  · rw [←u.stop]
    exact ⟨v.tip,v.apart.symm⟩
  intro y h
  exact ⟨(u.reach _ h.1).1,(u.reach _ h.1).2,fun eq => h.2 (eq.trans u.gate.symm)⟩

omit [LE P] [Field F] in
theorem separateZero {w : World} {cs : List Nat} {z : Nat → Lex P}
    (free : ∀ l ∈ cs, w.S l i = true → w.S l j = true → z l = 0) :
    sep w.S z cs i j = depth w.S z cs i + depth w.S z cs j := by
  induction cs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons l ls ih =>
    rw [sep,depth,depth,ih (fun l h => free l (List.mem_cons_of_mem _ h))]
    cases a : w.S l i <;> cases c : w.S l j <;> simp
    all_goals first | grind only | (rw [free l List.mem_cons_self a c];grind only)

def Bridge (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (δ : Lex P) (i j : Nat) :=
  let z := openOne s b k m i j δ
  (s.desk.bump δ).s.g.h i + (s.desk.bump δ).s.g.h j = 0 ∧
  ((i ∈ z.shelf.rows ∧ j ∈ z.shelf.cols ∧ (retired b k m).M i j ≠ 0) ∨
   (j ∈ z.shelf.rows ∧ i ∈ z.shelf.cols ∧ (retired b k m).M j i ≠ 0))

namespace Break
variable (a : Break s b k r g m sc δ)
include a

theorem unchanged (guards : RebuildGateGeometry.GateRule b.w b.M k)
    (mi : i ∈ b.w.panel) (ii : b.w.S k i = true) (it : i ≠ tip b.w k)
    (mj : j ∈ b.w.panel) (ij : b.w.S k j = true) (jt : j ≠ tip b.w k) :
    (retired b k m).M i j = b.M i j := by
  have x := survives m mi ii it
  have y := survives m mj ij jt
  have locked : ∀ u ∈ (retired b k m).w.panel, b.w.S k u = true →
      ¬ Touch b.M (bud b.w k) u := by
    intro u hu inside hit
    have slotU := (guards.2 _ _ hit (RebuildMove.budSlot _ _)).resolve_left
      (fun eq => Bool.false_ne_true ((RebuildMove.sides m).2.symm.trans (eq.trans inside)))
    have out := oldAway a.br.toExt hu
    exact slotU.elim out.1 out.2
  rw [←a.br.sch _ x _ y]
  apply Classical.byContradiction
  intro e
  obtain ⟨u,v⟩ := RebuildGraftDual.changed e
  have l := locked i x ii
  have u' := locked j y ij
  unfold bud at l u'
  split at l
  next eq => exact l (.inr u)
  next eq => rw [ite_eq_right eq] at u'; exact u' (.inl v)

theorem join (guards : RebuildGateGeometry.GateRule b.w b.M k)
    (u : Inside q G b k g) (h : q.Join G i j) : Bridge s b k m δ i j := by
  obtain ⟨mi,mj,_,_,it,jt,_,_,ne,hit,_⟩ := h
  obtain ⟨l,ii⟩ := u.reach i mi
  obtain ⟨v,ij⟩ := u.reach j mj
  obtain ⟨nz,tie⟩ := u.tie _ _ hit
  rw [u.stop] at it jt
  have del : Touch (retired b k m).M i j := by
    rw [Touch,a.unchanged guards l ii it v ij jt,a.unchanged guards v ij jt l ii it]
    exact nz
  have split : sep b.w.S b.p.q b.cs i j =
      depth b.w.S b.p.q b.cs i + depth b.w.S b.p.q b.cs j :=
    separateZero (w:=b.w) (fun l hl x y => (u.split l hl i mi j mj x y).resolve_left ne)
  refine ⟨?_,?_⟩
  · rw [a.map l,a.map v]
    unfold BoardHeight.h ParityProgressWitness.height
    grind only
  have sp := a.sparse (e:=i) (p:=j)
  exact del.imp (fun u => ⟨(sp.2 _ _ u).1,(sp.2 _ _ u).2,u⟩)
    (fun u => ⟨(sp.2 _ _ u).1,(sp.2 _ _ u).2,u⟩)

#print axioms unchanged
#print axioms join
end Break
end BoardCalendar
