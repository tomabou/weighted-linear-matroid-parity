import RouteDual
import FreshGate
import QuadTicket
import Explore

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Extend the block map outside a refreshed ticket while reserving one
pair of fresh positions for each key. The sender forest and the lists
associated with it keep their original values. -/
namespace TicketAtlas
open Lean.Grind ParityCode ParityBud ParityGuard ParityCollision ParityExplore
  ParitySenderTrack ImmReady

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  (w : Packet.Ticket u sc)

def s := FreshGate.ext (axis w.p) w.p.dual.S

def g := { w.p.g with block := fun i => if i ∈ axis w.p then w.p.g.block i else (i - (FreshGate.limit (axis w.p)+1))/2 }

theorem block {i : Nat} (hi : i ∈ axis w.p) : (g w).block i = w.p.g.block i :=
  if_pos hi

theorem sender {i : Nat} (si : w.p.g.role i = .plus) : i ∈ axis w.p :=
  (QuadTicket.axes w _).mpr (.inl (Explore.real w i si))

theorem out {i : Nat} (si : w.p.g.role i = .plus) : w.p.atlas.J i ⊆ axis w.p :=
  fun _ hx => (QuadTicket.whole w si).2 (Explore.outlet w.p.atlas si hx)

theorem ins {i j : Nat} (si : w.p.g.role i = .plus)
    (e : w.p.units.prev (w.p.g.block i) = some j) : w.p.atlas.I i ⊆ axis w.p :=
  fun _ hx => (QuadTicket.step w si e).2 (List.mem_append_left _ hx)

theorem outside {i j : Nat} (e : w.p.graph.edge i j) (ne : (g w).block i ≠ (g w).block j) :
    w.p.g.block i ≠ w.p.g.block j := by
  obtain ⟨mi,mj⟩ := RouteDual.endpoints (p:=w.p) ((w.p.dual.edge i j).mp e).1
  rwa [block w mi,block w mj] at ne

def units : ParityUnits.Units (g w) Nat where
  ls := w.p.units.ls
  owner := w.p.units.owner
  depth := w.p.units.depth
  value := w.p.units.value
  prev := w.p.units.prev
  unit := w.p.units.unit
  privateLine := w.p.units.privateLine
  origin := w.p.units.origin
  parent := by
    intro i j si e
    rw [block w (sender w si)] at e
    obtain ⟨sj,dep⟩ := w.p.units.parent i j si e
    rw [block w (sender w si),block w (sender w sj)]
    exact ⟨sj,dep⟩
  ready := by
    intro i si
    rw [block w (sender w si)]
    exact w.p.units.ready i si

def atlas : Atlas (units w) (RouteDual.graph w.p (s w)) where
  J := w.p.atlas.J
  I := w.p.atlas.I
  gate := w.p.atlas.gate
  rev := w.p.atlas.rev
  shift := w.p.atlas.shift
  tight := by
    intro i j st e
    exact w.p.atlas.tight i j ⟨outside w e st.1,st.2⟩ e
  output := by
    intro v sv
    obtain ⟨own,h⟩ := w.p.atlas.output v sv
    refine ⟨own,?_⟩
    intro i mi
    obtain ⟨eq,z⟩ := h i mi
    refine ⟨?_,fun j ne e => z j (outside w e ne) e⟩
    rw [block w (out w sv mi),block w (sender w sv),eq]
  input := by
    intro v r sv e
    rw [block w (sender w sv)] at e
    obtain ⟨own,ed,h⟩ := w.p.atlas.input v r sv e
    refine ⟨own,ed,?_⟩
    intro j mj
    obtain ⟨eq,free,z⟩ := h j mj
    rw [block w (sender w sv)]
    refine ⟨block w (ins w sv e mj) |>.trans eq,free,?_⟩
    intro i si ne a p hp
    exact z i si (outside w a ne) a p hp
  listed := by
    intro v r sv e
    rw [block w (sender w sv)] at e ⊢
    exact w.p.atlas.listed v r sv e

theorem key {k i : Nat} (hk : k ∈ w.p.dual.cs) (si : s w k i = true) :
    (g w).block i = k := by
  by_cases hi : i ∈ axis w.p
  · rw [block w hi,w.hit.coords]
    change (if i = T u ∨ i = D u then ImmData.gate w.z / 2 else i/2) = k
    let r := ready u sc w.h.1 w.h.2.2.2 w.m
    rw [s,FreshGate.onAxis _ _ hi,w.hit.members] at si
    rw [w.hit.cuts] at hk
    rcases List.mem_cons.mp hk with e|h
    · subst k
      simp [ImmDual.sets,ImmDual.inside] at si
      have eq := r.data.together
      split <;> grind
    rw [ImmSpeed.old u r k h] at si
    split
    · rename_i m
      rw [r.off k h i (by simp; grind)] at si
      contradiction
    exact _root_.of_decide_eq_true si
  · simp only [s,FreshGate.ext,if_neg hi,decide_eq_true_eq] at si
    simp only [g,if_neg hi]
    unfold FreshGate.fresh at si
    omega

theorem confined : ∀ c, (RouteDual.graph w.p (s w)).pos c → ∀ i j,
    c i → c j → (g w).block i = (g w).block j := by
  rintro _ ⟨k,hk,_,rfl⟩ i j hi hj
  exact (key w hk hi).trans (key w hk hj).symm

theorem real : ParitySenderReal.Real (atlas w) w.p.B (lines u) := by
  have h := w.hit.valid.real
  refine ⟨h.nd,?_,?_,?_⟩
  · intro e he
    have a := (QuadTicket.axes w e.1).mpr (.inl (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩))
    have b := (QuadTicket.axes w e.2).mpr (.inl (ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩))
    rw [block w a,block w b]
    exact h.owner e he
  · intro v sv e
    rw [block w (sender w sv)] at e
    exact h.rootLine v sv e
  · intro i j si e
    rw [block w (sender w si)] at e
    exact h.full i j si e

#print axioms block
#print axioms sender
#print axioms out
#print axioms ins
#print axioms outside
#print axioms key
#print axioms confined
#print axioms real
end TicketAtlas
