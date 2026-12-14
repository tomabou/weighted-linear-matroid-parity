import PortLatchedView
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Only selected child blocks are required to have positive top quota.
Off the chosen fork replace *only the inlet* of a reversed sender by
its singleton gate. Its sole outlet, the exposed bud, belongs to no
mask, so this smaller inlet is always a legal port. The actual arm word
is unchanged. This avoids assuming away ties in unrelated components. -/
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


def UnderPaid (s : Frontline F P) (w : Books P) (c : Cutout) :=
  ∀ k∈w.cs,s.desk.s.g.block (w.link k).1∈c.keys s.desk.s.g.block → 0<w.q k

def localDiary (s : Frontline F P) (c : Cutout) (xs : Nat→List Nat) : Diary where
  I i := if s.desk.s.g.block i∈c.keys s.desk.s.g.block then
    (signedNotes s.desk s.mark xs).I i else [s.desk.s.entry i]
  J := (signedNotes s.desk s.mark xs).J

theorem Turnstile.paidHere (h : Turnstile sc u s w) (pos : UnderPaid s w c)
    (inside : s.desk.s.g.block i∈c.keys s.desk.s.g.block)
    (mb : s.mark (s.desk.s.g.block i)=some b) :
    ∃ k∈w.cs,0<w.q k ∧ ∀j∈s.desk.shelf.axes,
      w.sets k j=true ↔ s.desk.s.g.block j=s.desk.s.g.block i ∧ j≠b := by
  obtain ⟨k,mk,tag,key⟩ := h.ports.top _ _ mb
  have owner := (h.escrow.marks _ _ mb).2.1
  have here : s.desk.s.g.block (w.link k).1=s.desk.s.g.block i := by
    rcases tag with left|right
    · rwa [left] at owner
    rw [right] at owner
    exact (h.escrow.inner _ mk).trans owner
  exact ⟨k,mk,pos _ mk (here.symm ▸ inside),key⟩

namespace WordReserve
variable (p : WordReserve u s w xs) (h : Turnstile sc u s w)
include p h
theorem openOneCut (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (mb : s.mark (s.desk.s.g.block i)=some i)
    (pos : UnderPaid s w c) (inside : s.desk.s.g.block i ∈ c.keys s.desk.s.g.block) :
    let L := xs (s.desk.s.entry i)
    OneCut (w.wires s.desk) (L++[i]) L := by
  obtain ⟨k,mk,pay,key⟩ := h.paidHere pos inside mb
  have q := p.openBackward h si pr mb
  have off := (List.nodup_cons.mp q.nd).1
  have gate := (h.corner.book.entrance si pr).2
  refine .inr ⟨fun j=>w.sets k j=true,⟨k,mk,pay,rfl⟩,?_⟩
  intro j mj
  rcases List.mem_append.mp mj with ok|one
  · exact iff_of_true ((key _ (q.axis ok)).mpr
      ⟨(q.group _ ok).trans gate,fun e=>off (e ▸ ok)⟩) ok
  obtain rfl := List.mem_singleton.mp one
  exact iff_of_false (fun eq=>Bool.false_ne_true
    (((h.escrow.marks _ _ mb).2.2 k mk).symm.trans eq)) off


theorem openPorts (pos : UnderPaid s w c) :
    (localDiary s c xs).Ports s.desk (w.wires s.desk) := by
  have v := h.corner
  constructor
  · intro i si
    dsimp only [localDiary]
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
      have q := p.openOutward h si mb ne
      obtain ⟨off,nd⟩ := List.nodup_cons.mp q.nd
      refine ⟨q.here,portFromWord nd q.here q.only
        (q.traces h.escrow.toNetwork h.table mb),?_⟩
      intro j mj
      refine ⟨q.group _ mj,fun cj=>?_⟩
      have code := h.ports.sweep _ _ mb i (v.live si) rfl ne.symm (.inl (v.book.candidate si))
      have rel := h.ports.sweep _ _ mb j (q.axis mj) (q.group _ mj)
        (fun e=>off (e ▸ mj)) (.inl cj)
      exact rel.trans (code.symm.trans si)
  intro i r si pr
  dsimp only [localDiary]
  by_cases neg : s.mark (s.desk.s.g.block i)=some i
  · obtain ⟨a,b⟩ := signedNotes.reversed neg xs
    rw [b]
    by_cases inside : s.desk.s.g.block i∈c.keys s.desk.s.g.block
    · rw [if_pos inside,a]
      have q := p.openIncoming h si pr neg
      exact ⟨(p.openBackward h si pr neg).here,q.1,p.openOneCut h si pr neg pos inside,q.2⟩
    rw [if_neg inside]
    refine ⟨List.mem_cons_self,ParityGrowth.onePort _ _ List.mem_cons_self ?_,
      .inl (fun _ _ l r=>(List.mem_singleton.mp l).trans (List.mem_singleton.mp r).symm),?_⟩
    · rintro _ ⟨k,m,_,rfl⟩ _ j mj on
      rcases List.mem_append.mp mj with left|right
      · exact List.mem_singleton.mp left
      obtain rfl := List.mem_singleton.mp right
      exact False.elim (Bool.false_ne_true (((h.escrow.marks _ _ neg).2.2 k m).symm.trans on))
    intro j mj
    obtain rfl := List.mem_singleton.mp mj
    exact ⟨(v.book.entrance si pr).2,fun e=>h.entryDistinct si pr (List.mem_singleton.mp e),
      (v.book.parent _ _ si pr).2.2.1⟩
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
  simp only [a,ite_self]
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
      (List.nodup_cons.mp (p.openOutward h si mb ne).nd).1


#print axioms openOneCut
#print axioms openPorts
end WordReserve
end PortChart.Exit
