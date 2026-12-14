import BoardWalk
/-!
A child is a singleton side plus its mate, or an odd slot plus its bud.
Select the one slot endpoint that is either the gate or matched out.
Oddness and the old tight matching's crossing constraint prove that the
selector is total and unambiguous. Nothing about the new forest is used.
-/
namespace BoardWalk
open ParityBR

structure Tiles where
  cells : List Nat
  units : List Nat
  key : Nat → Nat
  base : Nat → Nat
  slot : Nat → List Nat
  mate : Nat → Nat
  g : Nat
  t : Nat

namespace Tiles

def flies (a : Tiles) (k i : Nat) : Bool :=
  decide (i = a.g ∨ a.mate i = a.t ∨ a.key (a.mate i) ≠ k ∨ a.mate i = a.base k)

def port (a : Tiles) (k : Nat) := ((a.slot k).find? (a.flies k)).getD 0

def pair (a : Tiles) (i : Nat) :=
  let k := a.key i
  if i = a.base k then a.port k else a.base k

def Visible (a : Tiles) (i : Nat) :=
  i = a.t ∨ i = a.base (a.key i) ∨ i = a.port (a.key i)

instance (a : Tiles) (i : Nat) : Decidable (a.Visible i) := by unfold Visible; infer_instance

def ports (a : Tiles) := a.cells.filter fun i => decide (a.Visible i)

structure Layout (a : Tiles) (G : Graph Nat) : Prop where
  nd : a.cells.Nodup
  gate : a.g ∈ a.cells
  tip : a.t ∈ a.cells
  apart : a.g ≠ a.t
  covered : ∀ i ∈ a.cells, i ≠ a.t → a.key i ∈ a.units
  anchor : ∀ k ∈ a.units, a.base k ∈ a.cells ∧ a.base k ≠ a.t ∧ a.key (a.base k) = k
  domain : ∀ k ∈ a.units, a.slot k ⊆ a.cells
  side : ∀ k ∈ a.units, ∀ i ∈ a.cells,
    i ∈ a.slot k ↔ i ≠ a.t ∧ a.key i = k ∧ i ≠ a.base k
  simple : ∀ k ∈ a.units, (a.slot k).Nodup
  odd : ∀ k ∈ a.units, (a.slot k).length % 2 = 1
  cut : ∀ k ∈ a.units, OneCut G a.cells (a.slot k)
  matching : Match G (stays a.cells (· = a.g)) a.mate

variable {a : Tiles} {G : Graph Nat} {k i j : Nat}

theorem listed : i ∈ a.ports ↔ i ∈ a.cells ∧ a.Visible i := by
  simp only [ports,List.mem_filter,decide_eq_true_eq]

namespace Layout
variable (h : a.Layout G)
include h

theorem possible (m : k ∈ a.units) (mi : i ∈ a.slot k) :
    a.flies k i = true ↔ i = a.g ∨ a.mate i ∉ a.slot k := by
  by_cases gi : i = a.g
  · simp [flies,gi]
  have y := (h.matching.maps i ⟨h.domain _ m mi,gi⟩).1
  simp only [flies,decide_eq_true_eq,h.side k m _ y]
  grind only

theorem occurs (m : k ∈ a.units) :
    ∃ i ∈ a.slot k, a.flies k i = true := by
  by_cases g : a.g ∈ a.slot k
  · exact ⟨a.g,g,(h.possible m g).mpr (.inl rfl)⟩
  apply Classical.byContradiction
  intro no
  have p := even h.matching (h.simple _ m) (fun i mi =>
    ⟨h.domain _ m mi,fun e => g (e ▸ mi)⟩) (fun i hi =>
      Classical.byContradiction (fun n => no ⟨i,hi,(h.possible m hi).mpr (.inr n)⟩))
  exact Nat.zero_ne_one (p.symm.trans (h.odd _ m))

theorem point (m : k ∈ a.units) :
    a.port k ∈ a.slot k ∧ (a.port k = a.g ∨ a.mate (a.port k) ∉ a.slot k) := by
  unfold port
  cases e : (a.slot k).find? (a.flies k) with
  | none =>
    obtain ⟨i,mi,p⟩ := h.occurs m
    exact False.elim ((List.find?_eq_none.mp e i mi) p)
  | some z =>
    have mz := List.mem_of_find?_eq_some e
    exact ⟨mz,(h.possible m mz).mp (List.find?_some e)⟩

theorem sole (m : k ∈ a.units) (mi : i ∈ a.slot k)
    (openEnd : i = a.g ∨ a.mate i ∉ a.slot k) : i = a.port k := by
  have allowed : Allowed G (· = a.g) := fun _ _ _ _ l r => l.2.trans r.2.symm
  have exit (u : Nat) (mu : u ∈ a.slot k) (hu : u = a.g ∨ a.mate u ∉ a.slot k)
      (n : u ≠ a.g) : leaves (a.slot k) (· = a.g) a.mate u :=
    ⟨mu,n,hu.resolve_left n⟩
  obtain ⟨pm,pf⟩ := h.point m
  have inc := h.domain _ m
  have cut := h.cut _ m
  have ex := fun {j} (e : leaves (a.slot k) (· = a.g) a.mate j) =>
    exclusion h.matching inc cut allowed (h.simple _ m) (h.odd _ m) e
  by_cases ig : i = a.g
  · by_cases pg : a.port k = a.g
    · exact ig.trans pg.symm
    exact False.elim (ex (exit _ pm pf pg) i mi ig)
  have E := exit _ mi openEnd ig
  exact single_exit h.matching inc cut i _ E (exit _ pm pf (ex E _ pm))

theorem portKey (m : k ∈ a.units) :
    a.port k ∈ a.cells ∧ a.port k ≠ a.t ∧ a.key (a.port k) = k ∧ a.port k ≠ a.base k := by
  have p := (h.point m).1
  have mem := h.domain _ m p
  exact ⟨mem,(h.side k m _ mem).mp p⟩

theorem eligible (mi : i ∈ a.cells) (n : i ≠ a.t) (x : i ≠ a.base (a.key i))
    (u : i = a.g ∨ a.mate i ∉ a.slot (a.key i)) : a.Visible i :=
  .inr (.inr (h.sole (h.covered _ mi n)
    ((h.side _ (h.covered _ mi n) _ mi).mpr ⟨n,rfl,x⟩) u))

theorem closed (mi : i ∈ a.ports) (n : i ≠ a.g) :
    a.mate i ∈ a.ports := by
  obtain ⟨ci,vi⟩ := listed.mp mi
  have d : stays a.cells (· = a.g) i := ⟨ci,n⟩
  obtain ⟨cm,gm⟩ := h.matching.maps i d
  refine listed.mpr ⟨cm,?_⟩
  by_cases mt : a.mate i = a.t
  · exact .inl mt
  by_cases mb : a.mate i = a.base (a.key (a.mate i))
  · exact .inr (.inl mb)
  refine h.eligible cm mt mb (.inr ?_)
  rw [h.matching.inv i d]
  intro inside
  have k := h.covered _ cm mt
  obtain ⟨it,ke,ib⟩ := (h.side _ k _ ci).mp inside
  rw [Visible,ke] at vi
  have eq := (vi.resolve_left it).resolve_left ib
  have pass := (h.point k).2
  rw [←eq] at pass
  exact (pass.resolve_left n) ((h.side _ k _ cm).mpr ⟨mt,rfl,mb⟩)

#print axioms occurs
#print axioms sole
#print axioms closed
end Layout
end Tiles
end BoardWalk
