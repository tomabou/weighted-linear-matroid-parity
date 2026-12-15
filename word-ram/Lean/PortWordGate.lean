import PortWordReserve
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Incoming and outgoing ports, signed at the marked bud. The incoming
negative port is allowed to use only its own positive top. No assumption
about payment of unrelated cuts is made here. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
open Sweeper (Weather Witness Clear Pass Repair)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {F P : Type} {u : Input F P} {a : Desk F P} {s z : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat} {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}
open ParityBR ParityBRUnique ParitySenderCuts
open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {δ : Lex P}


def ChargedReverse (s : Frontline F P) (w : Books P) : Prop :=
  ∀ i, s.desk.s.g.role i=.plus → s.mark (s.desk.s.g.block i)=some i →
    ∃ k∈w.cs, 0<w.q k ∧ ∀ j∈s.desk.shelf.axes,
      w.sets k j=true ↔ s.desk.s.g.block j=s.desk.s.g.block i ∧ j≠i

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] [Field F] [DecidableEq F] [DecidableLE P] in
theorem ChargedReverse.paid (h : Ports s.desk s.mark w) (pos : w.paidAll) :
    ChargedReverse s w := by
  intro i _ m
  obtain ⟨k,mk,_,ok⟩ := h.top _ _ m
  exact ⟨k,mk,pos k mk,ok⟩

namespace WordReserve
variable (p : WordReserve u s w xs) (h : Station sc u s w)
include p h

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem incoming (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (mb : s.mark (s.desk.s.g.block i)=some i) :
    let L := xs (s.desk.s.entry i)
    Port (w.wires s.desk) (L++[i]) L (s.desk.s.entry i) ∧
      (∀ j∈L, s.desk.s.g.block j=s.desk.s.g.block i ∧
        j∉[i] ∧ s.desk.s.g.role j≠.plus) := by
  have v := h.armed.ready.live
  have q := p.backward h si pr mb
  obtain ⟨off,nd⟩ := List.nodup_cons.mp q.nd
  have key := (v.book.entrance si pr).2
  have gate : s.mark (s.desk.s.g.block (s.desk.s.entry i))=some i :=
    (congrArg s.mark key).trans mb
  have core := portFromWord nd q.here q.only
    (q.traces h.escrow.toNetwork h.armed.ready.table gate)
  refine ⟨⟨core.nd,core.odd,core.child.unique,?_,core.child.odd⟩,?_⟩
  · rintro _ ⟨k,m,_,rfl⟩ _ _ _ j mj cj
    rcases List.mem_append.mp mj with ok|one
    · exact ok
    obtain rfl := List.mem_singleton.mp one
    exact False.elim (Bool.false_ne_true ((h.escrow.marks _ _ mb).2.2 _ m
      |>.symm.trans cj))
  intro j mj
  have group := (q.group _ mj).trans key
  have dif : j≠i := fun e=>off (e ▸ mj)
  refine ⟨group,fun m=>dif (List.mem_singleton.mp m),?_⟩
  intro sj
  have rel := h.ports.sweep _ _ mb j (q.axis mj) group dif (.inl (v.book.candidate sj))
  rw [si,sj] at rel
  contradiction

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem oneCut (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (mb : s.mark (s.desk.s.g.block i)=some i)
    (pos : ChargedReverse s w) :
    let L := xs (s.desk.s.entry i)
    OneCut (w.wires s.desk) (L++[i]) L := by
  obtain ⟨k,mk,pay,key⟩ := pos i si mb
  have q := p.backward h si pr mb
  have off := (List.nodup_cons.mp q.nd).1
  have gate := (h.armed.ready.live.book.entrance si pr).2
  refine .inr ⟨fun j=>w.sets k j=true,⟨k,mk,pay,rfl⟩,?_⟩
  intro j mj
  rcases List.mem_append.mp mj with ok|one
  · exact iff_of_true ((key _ (q.axis ok)).mpr
      ⟨(q.group _ ok).trans gate,fun e=>off (e ▸ ok)⟩) ok
  obtain rfl := List.mem_singleton.mp one
  exact iff_of_false (fun eq=>Bool.false_ne_true
    (((h.escrow.marks _ _ mb).2.2 k mk).symm.trans eq)) off

#print axioms incoming
#print axioms oneCut
end WordReserve
end PortChart.Exit

