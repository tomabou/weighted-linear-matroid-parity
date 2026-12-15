import PortWordGate
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Construction of the full signed diary from actual interior words.
At a meet the lack of an unpaid fenced collision follows from Season. -/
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


namespace WordReserve
variable (p : WordReserve u s w xs) (h : Station sc u s w)
include p h

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem exitOdd (si : s.desk.s.g.role i=.plus)
    (S : Nat→Bool) (pos : (w.wires s.desk).pos (fun j=>S j=true)) :
    Odd S ((signedNotes s.desk s.mark xs).J i) := by
  cases mb : s.mark (s.desk.s.g.block i) with
  | none => simpa [signedNotes,mb] using singletonOdd S i
  | some b =>
    by_cases eq : b=i
    · simpa [signedNotes,mb,eq] using singletonOdd S i
    simpa [signedNotes,mb,eq] using
      (p.outward h si mb eq).traces h.escrow.toNetwork h.armed.ready.table mb S pos

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem entryOdd (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (S : Nat→Bool) (pos : (w.wires s.desk).pos (fun j=>S j=true)) :
    Odd S ((signedNotes s.desk s.mark xs).I i) := by
  by_cases mb : s.mark (s.desk.s.g.block i)=some i
  · have m := (congrArg s.mark (h.armed.ready.live.book.entrance si pr).2).trans mb
    simpa [signedNotes,mb] using
      (p.backward h si pr mb).traces h.escrow.toNetwork h.armed.ready.table m S pos
  simpa [signedNotes,mb] using singletonOdd S (s.desk.s.entry i)

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem ports (pos : ChargedReverse s w) :
    (signedNotes s.desk s.mark xs).Ports s.desk (w.wires s.desk) := by
  have v := h.armed.ready.live
  constructor
  · intro i si
    by_cases sm : (signedNotes s.desk s.mark xs).J i=[i]
    · rw [sm]
      refine ⟨List.mem_cons_self,ParityGrowth.onePort _ _ List.mem_cons_self
        (fun _ _ _ _ hi _=>List.mem_singleton.mp hi),?_⟩
      intro j mj
      obtain rfl := List.mem_singleton.mp mj
      exact ⟨rfl,fun _=>si⟩
    cases mb : s.mark (s.desk.s.g.block i) with
    | none => exact False.elim (sm (by simp [signedNotes,mb]))
    | some b =>
      have ne : b≠i := by intro e;subst b; exact sm (by simp [signedNotes,mb])
      simp only [signedNotes,mb,if_neg ne]
      have q := p.outward h si mb ne
      obtain ⟨off,nd⟩ := List.nodup_cons.mp q.nd
      refine ⟨q.here,portFromWord nd q.here q.only
        (q.traces h.escrow.toNetwork h.armed.ready.table mb),?_⟩
      intro j mj
      refine ⟨q.group _ mj,fun cj=>?_⟩
      have code := h.ports.sweep _ _ mb i (v.live si) rfl ne.symm (.inl (v.book.candidate si))
      have rel := h.ports.sweep _ _ mb j (q.axis mj) (q.group _ mj)
        (fun e=>off (e ▸ mj)) (.inl cj)
      exact rel.trans (code.symm.trans si)
  intro i r si pr
  by_cases neg : s.mark (s.desk.s.g.block i)=some i
  · obtain ⟨a,b⟩ := signedNotes.reversed neg xs
    rw [a,b]
    have q := p.incoming h si pr neg
    exact ⟨(p.backward h si pr neg).here,q.1,p.oneCut h si pr neg pos,q.2⟩
  have gate : s.desk.s.g.role (s.desk.s.entry i)≠.plus := (v.book.parent _ _ si pr).2.2.1
  have key := (v.book.entrance si pr).2
  have iso : ∀ k∈w.cs, w.sets k (s.desk.s.entry i)=false := by
    intro k m
    cases mb : s.mark (s.desk.s.g.block i) with
    | none => exact h.ports.unmarked h.escrow.toNetwork ((congrArg _ key).trans mb) m
    | some b =>
      have ne : b≠i := fun e=>neg (mb.trans (congrArg some e))
      rw [h.gateOfOther si pr mb ne]
      exact (h.escrow.marks _ _ mb).2.2 _ m
  have a : (signedNotes s.desk s.mark xs).I i=[s.desk.s.entry i] := if_neg neg
  rw [a]
  refine ⟨List.mem_cons_self,ParityGrowth.onePort _ _ List.mem_cons_self ?_,
    Or.inl (fun _ _ l e=>(List.mem_singleton.mp l).trans (List.mem_singleton.mp e).symm),?_⟩
  · rintro _ ⟨k,m,_,rfl⟩ on
    exact False.elim (Bool.false_ne_true ((iso _ m).symm.trans on))
  intro j mj
  obtain rfl := List.mem_singleton.mp mj
  refine ⟨key,?_,gate⟩
  cases mb : s.mark (s.desk.s.g.block i) with
  | none => simpa [signedNotes,mb] using h.entryDistinct si pr
  | some b =>
    have ne : b≠i := fun e=>neg (mb.trans (congrArg some e))
    simpa [signedNotes,mb,ne,h.gateOfOther si pr mb ne] using
      (List.nodup_cons.mp (p.outward h si mb ne).nd).1

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem traces : (signedNotes s.desk s.mark xs).Traces s.desk (w.wires s.desk) (graph u) := by
  refine ⟨fun S q _ _ si pr=>p.entryOdd h si pr S q,fun S q _ si=>p.exitOdd h si S q,
    ?_,fun _ _ si pr=>(p.bundle h si pr).real⟩
  intro i si root
  simpa [signedNotes,h.plain.root i si root] using h.shortRoot si root

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem saved : SavedWires s.desk w (signedNotes s.desk s.mark xs) := by
  refine ⟨?_,fun _ _ si pr=>(p.bundle h si pr).saved⟩
  intro i si root
  have m := h.plain.root _ si root
  simp only [signedNotes,m]
  apply h.ports.visitFree h.escrow.toNetwork
  intro j mj
  obtain rfl := List.mem_singleton.mp mj
  exact m

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem cards (pos : ChargedReverse s w) (cab : Cabinet s w) :
    Cards u s w (signedNotes s.desk s.mark xs) :=
  cab.cards h (p.ports h pos) (p.traces h) (p.saved h)

theorem atMeet (season : Season s w) (cab : Cabinet s w)
    (hit : s.desk.meet=some (i,j)) :
    Cards u s w (signedNotes s.desk s.mark xs) :=
  p.cards h (.paid h.ports (season.atMeet h.armed.ready.live hit)) cab

#print axioms ports
#print axioms cards
#print axioms atMeet
end WordReserve
end PortChart.Exit

