import PortChartSeam

/-!
# Growing the first positive price on a newly written ward

Every new quota either contains the full ward word or misses the
entire word. Old quotas remain. Edges are compared on arbitrary
distinct internal labels, not just the old matched pairs.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR ParityBRUnique ParitySenderCuts
variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}
  {δ : Lex P}

theorem Ports.tickEdge (z : Ports a mark w) (net : Network u a mark w)
    (mb : mark (a.s.g.block i)=some b) (mi : i∈a.shelf.axes)
    (mj : j∈a.shelf.axes) (eq : a.s.g.block i=a.s.g.block j) (ne : i≠j) :
    (w.wires a).edge i j ↔ ((w.tick a mark δ).wires (a.bump δ)).edge i j := by
  apply and_congr Iff.rfl
  change sep w.sets w.q w.cs i j = w.p i + w.p j ↔
    sep w.sets (w.tick a mark δ).q w.cs i j =
      (w.p i + velocity a mark δ i)+(w.p j+velocity a mark δ j)
  rw [z.innerCost net mi mj mb eq ne]
  grind

variable [DecidableEq F] [DecidableLE P]

theorem Ward.dichotomy (q : Ward u s.desk w i b L) (h : Station sc u s w)
    (season : Season s w) (mb : s.mark (s.desk.s.g.block i)=some b)
    (m : k∈w.cs) (zero : ¬0<w.q k) :
    (∀ j∈L,w.sets k j=true) ∨ (∀ j∈L,w.sets k j=false) := by
  obtain ⟨_,z,key,which⟩ := (season k m).resolve_left zero
  by_cases same : s.desk.s.g.block (w.link k).1=s.desk.s.g.block i
  · left
    rw [same,mb] at key
    obtain rfl := Option.some.inj key
    intro j mj
    exact h.ports.donor h.escrow.toNetwork m
      ((congrArg s.mark (q.group j mj)).trans mb) (q.axis mj)
      (fun e=>(List.nodup_cons.mp q.nd).1 (e ▸ mj)) which
  right
  intro j mj
  exact Bool.eq_false_iff.mpr (fun t=>same ((h.escrow.atKey m t).trans (q.group _ mj)))

variable [Std.IsLinearOrder P] [OrderedAdd P]
theorem Ward.clock (q : Ward u s.desk w i b L) (h : Station sc u s w)
    (season : Season s w) (mb : s.mark (s.desk.s.g.block i)=some b)
    (f : Forward s.desk s.mark) (pos : 0<δ) :
    Ward u (s.desk.bump δ) (w.tick s.desk s.mark δ) i b L := by
  refine ⟨q.here,q.nd,q.axis,q.group,⟨q.whole.real,q.whole.saved⟩,?_⟩
  apply Transfer.transfer (f:=id) (fun _=>rfl) (fun _=>Iff.rfl) _ _ _ q.only
  · intro j mj l ml ne
    exact h.ports.tickEdge h.escrow.toNetwork
      ((congrArg s.mark (q.group _ mj.1)).trans mb) (q.axis mj.1) (q.axis ml.1)
      ((q.group _ mj.1).trans (q.group _ ml.1).symm) ne
  · rintro _ ⟨k,m,_,rfl⟩
    by_cases p : 0<w.q k
    · exact .inr (.inr ⟨_,⟨k,m,p,rfl⟩,fun _ _=>Iff.rfl⟩)
    rcases q.dichotomy h season mb m p with all|off
    · exact .inr (.inl (fun _ m=>all _ m.1))
    exact .inl (fun _ _ v _=>False.elim (Bool.false_ne_true ((off _ v.1.1).symm.trans v.2)))
  rintro _ ⟨k,m,_,rfl⟩
  exact .inr (.inr ⟨_,⟨k,m,season.shifted h f pos k m,rfl⟩,fun _ _=>Iff.rfl⟩)

theorem Wards.clock (p : Wards u s.desk s.mark w xs) (h : Station sc u s w)
    (season : Season s w) (f : Forward s.desk s.mark) (pos : 0<δ) :
    Wards u (s.shift δ).desk (s.shift δ).mark (w.tick s.desk s.mark δ) xs :=
  fun _ _ si mb=>(p _ _ si mb).clock h season mb f pos

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Wards.awake (p : Wards u s.desk s.mark w xs) (h : Station sc u s w)
    (f : Forward s.desk s.mark)
    (m : j∈s.desk.shelf.axes) (idle : s.desk.s.g.role j=.idle) (i : Nat) :
    Wards u (s.rising i j).desk (s.rising i j).mark w xs := by
  intro y d live mb
  change s.mark (s.desk.s.g.block y)=some d at mb
  have role := f _ _ mb
  have diff : s.desk.s.g.block y≠s.desk.s.g.block j := by
    intro eq
    have ne : j≠d := by intro e;rw [e,role] at idle;contradiction
    have no := h.ports.sweep _ _ mb j m eq.symm ne (.inr idle)
    rw [role,idle] at no
    contradiction
  have on := (Desk.Discovery.off (x:=i) (p:=s.pool j) diff).1.symm.trans live
  have q := p y d on mb
  exact ⟨q.here,q.nd,q.axis,q.group,q.whole,q.only⟩

#print axioms Ports.tickEdge
#print axioms Ward.dichotomy
#print axioms Ward.clock
#print axioms Wards.clock
#print axioms Wards.awake
end PortChart.Exit
