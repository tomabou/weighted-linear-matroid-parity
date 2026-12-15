import PortChartBundle

/-!
# Reading every outgoing or entering word from an active-owner array

In an unmarked block all data come from the labelled pair itself; in a
marked forward block the entrance is the active bud. This also proves
that at most one exposed candidate in the block fails to be a sender.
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

def notes (a : Desk F P) (mark : Nat→Option Nat) (xs : Nat→List Nat) : Diary where
  I i := [a.s.entry i]
  J i := if mark (a.s.g.block i)=none then [i] else xs i

theorem Ports.visitFree (z : Ports a mark w) (net : Network u a mark w)
    (off : ∀ i∈L,mark (a.s.g.block i)=none) : w.Visits L := by
  intro k m
  obtain ⟨t,e⟩ := z.cover _ m
  have x : (w.link k).1∉L := fun h=>(Option.some_ne_none _) (e.symm.trans (off _ h))
  have y : (w.link k).2∉L := fun h=>(Option.some_ne_none _)
    (e.symm.trans ((congrArg mark (net.inner _ m)).trans (off _ h)))
  exact ⟨iff_of_false x y,fun i mi on=>False.elim
    (Bool.false_ne_true ((z.unmarked net (off _ mi) m).symm.trans on))⟩

variable [Field F] [IntModule P] [LE P]
def Wards (u : Input F P) (a : Desk F P) (mark : Nat→Option Nat) (w : Books P)
    (xs : Nat→List Nat) : Prop :=
  ∀ i b,a.s.g.role i=.plus → mark (a.s.g.block i)=some b → Ward u a w i b (xs i)

variable [DecidableEq F] [DecidableLE P] {sc : Scalars P}
theorem Station.markedGate (h : Station sc u s w) (f : Forward s.desk s.mark)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (mb : s.mark (s.desk.s.g.block i)=some b) : s.desk.s.entry i=b := by
  have p := h.armed.ready.active i r si pr
  rw [mb] at p
  exact p.2.resolve_right (fun e=>by
    have z := f _ _ mb
    rw [e.1,si] at z
    contradiction)

theorem Station.two (h : Station sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (off : s.mark (s.desk.s.g.block i)=none) :
    ∀ j∈s.desk.shelf.axes,s.desk.s.g.block j=s.desk.s.g.block i ↔
      j=s.desk.s.entry i ∨ j=i := by
  have v := h.armed.ready.live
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

theorem Station.justGate (h : Station sc u s w) (f : Forward s.desk s.mark)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (cj : s.desk.s.candidate j=true) (same : s.desk.s.g.block j=s.desk.s.g.block i)
    (quiet : s.desk.s.g.role j≠.plus) : j=s.desk.s.entry i := by
  have live := h.armed.ready.live.bound _ cj
  cases mb : s.mark (s.desk.s.g.block i) with
  | none => exact ((h.two si pr mb _ live).mp same).resolve_right (fun e=>quiet (e.symm ▸ si))
  | some b =>
    rw [h.markedGate f si pr mb]
    apply Classical.byContradiction
    intro ne
    have z := h.ports.sweep _ _ mb j live same ne (.inl cj)
    rw [f _ _ mb] at z
    exact quiet z

theorem Station.gateOutside (h : Station sc u s w) (f : Forward s.desk s.mark)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (m : k∈w.cs) : w.sets k (s.desk.s.entry i)=false := by
  cases mb : s.mark (s.desk.s.g.block i) with
  | none =>
    have key : s.desk.s.g.block (s.desk.s.entry i)=s.desk.s.g.block i :=
      (h.armed.ready.live.book.entrance si pr).2
    exact h.ports.unmarked h.escrow.toNetwork ((congrArg _ key).trans mb) m
  | some b =>
    rw [h.markedGate f si pr mb]
    exact (h.escrow.marks _ _ mb).2.2 _ m

theorem Station.bareBundle (h : Station sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (off : s.mark (s.desk.s.g.block i)=none) : Bundle u w [s.desk.s.entry i,i] := by
  have two := h.two si pr off
  refine ⟨?_,h.ports.visitFree h.escrow.toNetwork ?_⟩
  · intro e m
    obtain ⟨l,z,_⟩ := h.escrow.realAxes h.armed.ready.table m
    simp only [List.mem_cons,List.not_mem_nil,or_false,←two _ l,←two _ z,h.escrow.whole _ m]
  intro j mj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mj
  rcases mj with rfl|rfl
  · exact (congrArg s.mark (h.armed.ready.live.book.entrance si pr).2).trans off
  exact off

omit [DecidableEq F] [DecidableLE P] in
theorem Wards.atStart (net : Ports a mark w) (free : w.cs=[]) : Wards u a mark w xs := by
  intro i b _ m
  obtain ⟨j,mj,_⟩ := net.top _ _ m
  rw [free] at mj
  contradiction

theorem Wards.bundle (p : Wards u s.desk s.mark w xs)
    (h : Station sc u s w) (f : Forward s.desk s.mark)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    Bundle u w ((notes s.desk s.mark xs).I i ++ (notes s.desk s.mark xs).J i) := by
  cases mb : s.mark (s.desk.s.g.block i) with
  | none =>
    simpa only [notes,ite_eq_left mb,List.cons_append,List.nil_append] using h.bareBundle si pr mb
  | some b =>
    have ne : s.mark (s.desk.s.g.block i)≠none := by rw [mb];exact Option.some_ne_none _
    simpa only [notes,ite_eq_right ne,h.markedGate f si pr mb,List.cons_append,List.nil_append]
      using (p _ _ si mb).whole

theorem Wards.exitOdd (p : Wards u s.desk s.mark w xs)
    (h : Station sc u s w) (si : s.desk.s.g.role i=.plus)
    (S : Nat→Bool) (pos : (w.wires s.desk).pos (fun j=>S j=true)) :
    Odd S ((notes s.desk s.mark xs).J i) := by
  cases mb : s.mark (s.desk.s.g.block i) with
  | none => simpa only [notes,ite_eq_left mb] using singletonOdd S i
  | some b =>
    have ne : s.mark (s.desk.s.g.block i)≠none := by rw [mb];exact Option.some_ne_none _
    simpa only [notes,ite_eq_right ne] using
      (p _ _ si mb).traces h.escrow.toNetwork h.armed.ready.table mb S pos

theorem Wards.notesLive (p : Wards u s.desk s.mark w xs)
    (h : Station sc u s w) (si : s.desk.s.g.role i=.plus)
    (mj : j∈(notes s.desk s.mark xs).J i) : j∈s.desk.shelf.axes := by
  change j∈(if s.mark (s.desk.s.g.block i)=none then [i] else xs i) at mj
  cases mb : s.mark (s.desk.s.g.block i) with
  | none =>
    rw [ite_eq_left mb,List.mem_singleton] at mj
    exact mj.symm ▸ h.armed.ready.live.live si
  | some b =>
    have ne : s.mark (s.desk.s.g.block i)≠none := by rw [mb];exact Option.some_ne_none _
    rw [ite_eq_right ne] at mj
    exact (p _ _ si mb).axis mj

theorem Wards.ports (p : Wards u s.desk s.mark w xs)
    (h : Station sc u s w) (f : Forward s.desk s.mark) :
    (notes s.desk s.mark xs).Ports s.desk (w.wires s.desk) := by
  constructor
  · intro i si
    cases mb : s.mark (s.desk.s.g.block i) with
    | none =>
      simp only [notes,ite_eq_left mb]
      refine ⟨List.mem_cons_self,ParityGrowth.onePort _ _ List.mem_cons_self
        (fun _ _ _ _ hi _=>List.mem_singleton.mp hi),?_⟩
      intro j mj
      obtain rfl := List.mem_singleton.mp mj
      exact ⟨rfl,fun _=>si⟩
    | some b =>
      have ne : s.mark (s.desk.s.g.block i)≠none := by rw [mb];exact Option.some_ne_none _
      simp only [notes,ite_eq_right ne]
      have q := p i b si mb
      obtain ⟨off,nd⟩ := List.nodup_cons.mp q.nd
      refine ⟨q.here,portFromWord nd q.here q.only
        (q.traces h.escrow.toNetwork h.armed.ready.table mb),?_⟩
      intro j mj
      refine ⟨q.group _ mj,fun c=>?_⟩
      have flipped := h.ports.sweep _ _ mb j (q.axis mj) (q.group _ mj)
        (fun e=>off (e ▸ mj)) (.inl c)
      rw [f _ _ mb] at flipped
      exact flipped
  intro i r si pr
  have v := h.armed.ready.live
  have gate : s.desk.s.g.role (s.desk.s.entry i)≠.plus := (v.book.parent _ _ si pr).2.2.1
  refine ⟨List.mem_cons_self,ParityGrowth.onePort _ _ List.mem_cons_self ?_,
    Or.inl (fun _ _ l h=>(List.mem_singleton.mp l).trans (List.mem_singleton.mp h).symm),?_⟩
  · rintro _ ⟨k,m,_,rfl⟩ on
    exact False.elim (Bool.false_ne_true ((h.gateOutside f si pr m).symm.trans on))
  intro j mj
  obtain rfl := List.mem_singleton.mp mj
  refine ⟨(v.book.entrance si pr).2,?_,gate⟩
  simp only [notes]
  cases mb : s.mark (s.desk.s.g.block i) with
  | none =>
    simp only [↓reduceIte,List.mem_singleton]
    exact fun e=>gate (e.symm ▸ si)
  | some b =>
    rw [ite_eq_right (Option.some_ne_none _),h.markedGate f si pr mb]
    exact (List.nodup_cons.mp (p i b si mb).nd).1

theorem Wards.traces (p : Wards u s.desk s.mark w xs)
    (h : Station sc u s w) (f : Forward s.desk s.mark) :
    (notes s.desk s.mark xs).Traces s.desk (w.wires s.desk) (graph u) := by
  refine ⟨fun _ _ _ _ _ _=>singletonOdd _ _,fun S q i si=>p.exitOdd h si S q,?_,
    fun _ _ si pr=>(p.bundle h f si pr).real⟩
  intro i si root
  simpa only [notes,ite_eq_left (h.plain.root i si root)] using h.shortRoot si root

theorem Wards.saved (p : Wards u s.desk s.mark w xs)
    (h : Station sc u s w) (f : Forward s.desk s.mark) :
    SavedWires s.desk w (notes s.desk s.mark xs) := by
  refine ⟨?_,fun _ _ si pr=>(p.bundle h f si pr).saved⟩
  intro i si root
  have m := h.plain.root _ si root
  simp only [notes,ite_eq_left m]
  apply h.ports.visitFree h.escrow.toNetwork
  intro j mj
  obtain rfl := List.mem_singleton.mp mj
  exact m

theorem Wards.cards (p : Wards u s.desk s.mark w xs)
    (h : Station sc u s w) (f : Forward s.desk s.mark) (cab : Cabinet s w) :
    Cards u s w (notes s.desk s.mark xs) :=
  cab.cards h (p.ports h f) (p.traces h f) (p.saved h f)

#print axioms Ports.visitFree
#print axioms Station.markedGate
#print axioms Station.two
#print axioms Station.justGate
#print axioms Station.gateOutside
#print axioms Station.bareBundle
#print axioms Wards.atStart
#print axioms Wards.bundle
#print axioms Wards.exitOdd
#print axioms Wards.notesLive
#print axioms Wards.ports
#print axioms Wards.traces
#print axioms Wards.saved
#print axioms Wards.cards
end PortChart.Exit
