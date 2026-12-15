import TicketSplit
import TicketLedger
import FreshGate

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! After the measured update, every listed cut is positive.
The freshly created cut receives the increment, and every earlier
cut receives the same increment on top of its former price. -/
namespace TicketCuts
open Lean.Grind ParityCode ParityBud ParityGuard ParityCollision ParityExplore
  ParitySenderPair ImmReady ParityPriceMotion

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  (k : Packet.Ticket u sc)

theorem privateKey {i j x : Nat} (hi : i ∈ k.p.dual.cs) (hj : j ∈ k.p.dual.cs)
    (a : k.p.dual.S i x = true) (b : k.p.dual.S j x = true) : i = j := by
  let r := ready u sc k.h.1 k.h.2.2.2 k.m
  rw [k.hit.cuts] at hi hj
  rw [k.hit.members] at a b
  rcases List.mem_cons.mp hi with e|hi
  · subst i
    rcases List.mem_cons.mp hj with e|hj
    · exact e.symm
    simp [ImmDual.sets,ImmDual.inside] at a
    rw [ImmSpeed.old u r j hj,r.off j hj _ (by simp; grind)] at b
    contradiction
  rw [ImmSpeed.old u r i hi] at a
  rcases List.mem_cons.mp hj with e|hj
  · subst j
    simp [ImmDual.sets,ImmDual.inside] at b
    rw [r.off i hi _ (by simp; grind)] at a
    contradiction
  rw [ImmSpeed.old u r j hj] at b
  exact (of_decide_eq_true a : x/2 = i).symm.trans (of_decide_eq_true b)

theorem disjoint : FreshGate.Disjoint (axis k.p) k.p.dual.S k.p.dual.cs :=
  fun _ hi _ hj _ _ a b => privateKey k hi hj a b

theorem prices (l : Nat) :
    k.p.dual.q l = (if l = ImmData.gate k.z / 2 then 0 else k.z.time) + k.y.x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := k.checked
  rw [k.hit.cut,q]
  rfl

theorem positive (l : Nat) : 0 < k.p.dual.q l := by
  obtain ⟨_,_,_,_,_,_,f,_⟩ := k.checked
  have p := f.pos
  have h := k.h.2.2.2.pos
  rw [prices k l]
  split <;> grind

theorem included {i j : Nat} (_f : meet k.p = some (i,j))
    (_uses : i = ImmData.child k.z ∨ j = ImmData.child k.z) :
    ∀ l ∈ k.p.dual.cs, 0 < k.p.dual.q l := fun l _ => positive k l

open ParitySenderTrack

theorem inlet {v w x : Nat} (sw : k.p.g.role w = .plus)
    (p : k.p.units.prev (k.p.g.block w) = some v) (m : x ∈ k.p.atlas.I w) :
    k.p.dual.S (ImmData.gate k.z / 2) x = false := by
  let r := ready u sc k.h.1 k.h.2.2.2 k.m
  rw [k.hit.inlet,List.mem_singleton] at m
  rw [k.hit.members,m,ImmAtlas.input]
  split
  · exact ImmStatic.bare u r _ List.mem_cons_self _ List.mem_cons_self
  next ne =>
    rw [k.hit.prev,QuadTicket.block k sw] at p
    obtain ⟨hk,_,eq,_⟩ := k.h.2.2.2.law.ok _ _ p
    have live := (ParityGrowth.live_iff u _).mpr (eq.symm ▸ hk)
    rw [ImmStatic.incidence u r _ _ live]
    simp [S,eq,ne]

theorem outlet {v x : Nat} (sv : k.p.g.role v = .plus) (m : x ∈ k.p.atlas.J v)
    (inside : k.p.dual.S (ImmData.gate k.z / 2) x = true) : T u ∈ k.p.atlas.J v := by
  apply (TicketSplit.outlet k sv).mpr
  apply Classical.byContradiction
  intro ne
  rw [k.hit.outlet,ImmAtlas.output,if_neg ne,List.mem_singleton] at m
  rw [k.hit.members,m] at inside
  simp [ImmDual.sets,ImmDual.inside] at inside
  have d := ImmData.actual u sc k.h.1 k.h.2.2.2 k.m
  have h := QuadTicket.sender k sv
  rcases inside with a|a|a
  · exact fresh u _ (.inl a) (ParityGrowth.live u _ _ _ _ h)
  · rw [a,d.sg] at h
    contradiction
  exact ne a

theorem contact {v x y : Nat} {xs : List Nat} (h : Way k.p.units v xs y)
    (m : x ∈ arm k.p.atlas v xs) (inside : k.p.dual.S (ImmData.gate k.z / 2) x = true) :
    T u ∈ arm k.p.atlas v xs := by
  induction h with
  | last s =>
    simp only [arm,tail,List.flatMap_nil,List.append_nil] at m ⊢
    exact outlet k s m inside
  | next s p _ ih =>
    rw [arm,tail_step] at m ⊢
    rcases List.mem_append.mp m with j|later
    · exact List.mem_append_left _ (outlet k (k.p.units.parent _ _ s p).1 j inside)
    rcases List.mem_append.mp later with a|b
    · rw [inlet k s p a] at inside
      contradiction
    exact List.mem_append_right _ (List.mem_append_right _ (ih b))

theorem untouched {i j : Nat} (f : meet k.p = some (i,j))
    (h : ¬ (i = ImmData.child k.z ∨ j = ImmData.child k.z)) :
    pop (k.p.dual.S (ImmData.gate k.z / 2)) (path k.p.atlas i j) = 0 := by
  obtain ⟨⟨_,si,sj⟩,_,_⟩ := ParitySenderScan.found _ _ (dis k.hit.valid) f
  apply (ParityTight.zero _).mpr
  intro x mx inside
  apply h
  apply (TicketSplit.used k f).mp
  rcases List.mem_append.mp mx with mi|mj
  · exact List.mem_append_left _ (contact k (generated k.p.units si).2 mi inside)
  exact List.mem_append_right _ (contact k (generated k.p.units sj).2 mj inside)

#print axioms privateKey
#print axioms disjoint
#print axioms prices
#print axioms positive
#print axioms included
#print axioms inlet
#print axioms outlet
#print axioms contact
#print axioms untouched
end TicketCuts
