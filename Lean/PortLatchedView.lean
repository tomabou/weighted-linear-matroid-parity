import PortLatchedAtlas
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The signed entrance and isolated pair lemmas need no protection
of the exposed corner. They apply to ordinary and reversed children. -/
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

variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
set_option linter.unusedSectionVars false


theorem Turnstile.entryDistinct (h : Turnstile sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    s.desk.s.entry i≠i := fun e=>(h.corner.book.parent _ _ si pr).2.2.1 
      (show s.desk.s.g.role (s.desk.s.entry i)=.plus by rw [e,si])

theorem Turnstile.gateOfOther (h : Turnstile sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (mb : s.mark (s.desk.s.g.block i)=some b) (ne : b≠i) : s.desk.s.entry i=b := by
  have m := h.active i r si pr
  rw [mb] at m
  exact m.2.resolve_right (fun e=>ne e.1)


theorem Turnstile.two (h : Turnstile sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (off : s.mark (s.desk.s.g.block i)=none) :
    ∀ j∈s.desk.shelf.axes,s.desk.s.g.block j=s.desk.s.g.block i ↔
      j=s.desk.s.entry i ∨ j=i := by
  have v := h.corner
  obtain ⟨f,_,both⟩ := h.plain.tiny _ (v.live si) off
  have a := (both _ (v.live si)).mp rfl
  have gate := v.book.entrance si pr
  have gg : s.desk.s.entry i=f.1 ∨ s.desk.s.entry i=f.2 :=
    (both _ (v.bound _ gate.1)).mp gate.2
  have ne : s.desk.s.entry i≠i := fun e =>
    (v.book.parent _ _ si pr).2.2.1
      (show s.desk.s.g.role (s.desk.s.entry i) = .plus from (by rw [e,si]))
  intro j mj
  rw [both _ mj]
  grind


theorem Turnstile.bareBundle (h : Turnstile sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (off : s.mark (s.desk.s.g.block i)=none) : Bundle u w [s.desk.s.entry i,i] := by
  have two := h.two si pr off
  refine ⟨?_,h.ports.visitFree h.escrow.toNetwork ?_⟩
  · intro e m
    obtain ⟨l,z,_⟩ := h.escrow.realAxes h.table m
    simp only [List.mem_cons,List.not_mem_nil,or_false,←two _ l,←two _ z,h.escrow.whole _ m]
  intro j mj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mj
  rcases mj with rfl|rfl
  · exact (congrArg s.mark (h.corner.book.entrance si pr).2).trans off
  exact off


theorem Turnstile.barePoint (h : Turnstile sc u s w) (si : s.desk.s.g.role i=.plus)
    (off : s.mark (s.desk.s.g.block i)=none) (ax : j∈s.desk.shelf.axes)
    (same : s.desk.s.g.block j=s.desk.s.g.block i) : j∈ends (graph u) := by
  obtain ⟨e,he,both⟩ := h.plain.tiny _ (h.corner.live si) off
  rcases (both _ ax).mp same with rfl|rfl
  · exact (split_dummy _).subset (List.mem_append_left _ (List.mem_map_of_mem he))
  exact (split_dummy _).subset (List.mem_append_right _ (List.mem_map_of_mem he))


theorem Turnstile.reverseOther (h : Turnstile sc u s w)
    (si : s.desk.s.g.role i=.plus) (mb : s.mark (s.desk.s.g.block i)=some i)
    (sj : s.desk.s.g.role j=.plus) (eq : s.desk.s.g.block j=s.desk.s.g.block i) :
    j=i := by
  have v := h.corner
  apply Classical.byContradiction
  intro ne
  have rel := h.ports.sweep _ _ mb j (v.live sj) eq ne (.inl (v.book.candidate sj))
  rw [si,sj] at rel
  contradiction

theorem Turnstile.otherGate (h : Turnstile sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (cj : s.desk.s.candidate j=true) (eq : s.desk.s.g.block j=s.desk.s.g.block i)
    (no : s.desk.s.g.role j≠.plus)
    (fixed : s.mark (s.desk.s.g.block i)≠some i) :
    j=s.desk.s.entry i := by
  have v := h.corner
  cases mb : s.mark (s.desk.s.g.block i) with
  | none => exact ((h.two si pr mb _ (v.bound _ cj)).mp eq).resolve_right (fun e=>no (e.symm ▸ si))
  | some b =>
    have ne : b≠i := fun e=>fixed (mb.trans (congrArg some e))
    rw [h.gateOfOther si pr mb ne]
    apply Classical.byContradiction
    intro bad
    have code := h.ports.sweep _ _ mb i (v.live si) rfl ne.symm (.inl (v.book.candidate si))
    have rel := h.ports.sweep _ _ mb j (v.bound _ cj) eq bad (.inl cj)
    exact no (rel.trans (code.symm.trans si))

theorem Turnstile.single (h : Turnstile sc u s w) (fork : Fork h.corner.family x y c)
    (st : s.desk.s.before c=some r) (keep : s.desk.s.keep c i)
    (no : s.desk.s.g.role i≠.plus) (eq : s.desk.s.g.block i=s.desk.s.g.block c.neck) :
    c.i=c.j := by
  have gate := fork.root
  have pr : s.desk.s.prev (s.desk.s.g.block c.neck)=some r := gate.2.2.trans st
  by_cases mb : s.mark (s.desk.s.g.block c.neck)=some c.neck
  · by_cases e : c.i=c.j
    · exact e
    have neck : c.neck=c.i := by simp [Cutout.neck,e]
    rw [neck] at mb
    exact (h.reverseOther (ParitySenderTrack.start fork.left) mb (ParitySenderTrack.start fork.right) fork.share.symm).symm
  exact False.elim ((keep.2.2.resolve_left (by rw [st];exact Option.some_ne_none _))
    (h.otherGate gate.1 pr keep.1 eq no mb))


namespace WordReserve
variable (p : WordReserve u s w xs) (h : Turnstile sc u s w)
include p h

theorem openBackward (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (mb : s.mark (s.desk.s.g.block i)=some i) :
    Ward u s.desk w (s.desk.s.entry i) i (xs (s.desk.s.entry i)) := by
  have a := h.corner.book.entrance si pr
  exact p _ _ a.1 ((congrArg _ a.2).trans mb) (h.entryDistinct si pr)

theorem openOutward (si : s.desk.s.g.role i=.plus)
    (mb : s.mark (s.desk.s.g.block i)=some b) (ne : b≠i) :
    Ward u s.desk w i b (xs i) :=
  p _ _ (h.corner.book.candidate si) mb ne.symm


theorem openIncoming (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (mb : s.mark (s.desk.s.g.block i)=some i) :
    let L := xs (s.desk.s.entry i)
    Port (w.wires s.desk) (L++[i]) L (s.desk.s.entry i) ∧
      (∀ j∈L, s.desk.s.g.block j=s.desk.s.g.block i ∧
        j∉[i] ∧ s.desk.s.g.role j≠.plus) := by
  have v := h.corner
  have q := p.openBackward h si pr mb
  obtain ⟨off,nd⟩ := List.nodup_cons.mp q.nd
  have key := (v.book.entrance si pr).2
  have gate : s.mark (s.desk.s.g.block (s.desk.s.entry i))=some i :=
    (congrArg s.mark key).trans mb
  have core := portFromWord nd q.here q.only
    (q.traces h.escrow.toNetwork h.table gate)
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


#print axioms openBackward
#print axioms openIncoming
end WordReserve
#print axioms Turnstile.single
#print axioms Turnstile.bareBundle
end PortChart.Exit
