import PortWordRoute
import PortWordCards
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The physical candidate table determines the replacement inlet.
An off-bud non-sender in a negative block carries its own saved word,
not the word belonging to the current incoming gate. -/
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


omit [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]
  [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Topology.nest (h : Topology w) (a : Desk F P) : Nest (w.wires a) := by
  rintro _ _ ⟨i,mi,_,rfl⟩ ⟨j,mj,_,rfl⟩
  rcases h.lam i mi j mj with l|r|d
  · exact .inl l
  · exact .inr (.inl r)
  exact .inr (.inr (fun x hx hy=>Bool.false_ne_true ((d x hx).symm.trans hy)))

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Station.reverseOther (h : Station sc u s w)
    (si : s.desk.s.g.role i=.plus) (mb : s.mark (s.desk.s.g.block i)=some i)
    (sj : s.desk.s.g.role j=.plus) (eq : s.desk.s.g.block j=s.desk.s.g.block i) :
    j=i := by
  have v := h.armed.ready.live
  apply Classical.byContradiction
  intro ne
  have rel := h.ports.sweep _ _ mb j (v.live sj) eq ne (.inl (v.book.candidate sj))
  rw [si,sj] at rel
  contradiction

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Station.otherGate (h : Station sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (cj : s.desk.s.candidate j=true) (eq : s.desk.s.g.block j=s.desk.s.g.block i)
    (no : s.desk.s.g.role j≠.plus)
    (fixed : s.mark (s.desk.s.g.block i)≠some i) :
    j=s.desk.s.entry i := by
  have v := h.armed.ready.live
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

omit [DecidableEq P] in
theorem Station.single (h : Station sc u s w) (fork : Fork h.armed.ready.live.family x y c)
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
variable (p : WordReserve u s w xs) (h : Station sc u s w)
include p h

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem lock (paid : w.paidAll) (si : s.desk.s.g.role i=.plus) :
    Branch.Lock (w.wires s.desk) ((signedNotes s.desk s.mark xs).J i) := by
  by_cases e : (signedNotes s.desk s.mark xs).J i=[i]
  · rw [e]
    exact .inl (fun _ _ l r=>(List.mem_singleton.mp l).trans (List.mem_singleton.mp r).symm)
  cases mb : s.mark (s.desk.s.g.block i) with
  | none => exact False.elim (e (by simp [signedNotes,mb]))
  | some b =>
    have ne : b≠i := by intro z;subst b; exact e (by simp [signedNotes,mb])
    simp only [signedNotes,mb,if_neg ne]
    obtain ⟨k,m,_,top⟩ := h.ports.top _ _ mb
    have word := p.outward h si mb ne
    exact .inr ⟨_,⟨k,m,paid _ m,rfl⟩,fun j mj=>(top _ (word.axis mj)).mpr
      ⟨word.group _ mj,fun eq=>(List.nodup_cons.mp word.nd).1 (eq ▸ mj)⟩⟩

/- The requested word is the outgoing side of the requested *label*,
even if that label is not currently sending. -/
omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem replace (paid : w.paidAll) (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (cj : s.desk.s.candidate j=true) (eq : s.desk.s.g.block j=s.desk.s.g.block i)
    (no : s.desk.s.g.role j≠.plus) :
    let J := (signedNotes s.desk s.mark xs).J
    Branch.Passage s.desk.s.g (w.wires s.desk) (J i) i j (J j) := by
  by_cases mb : s.mark (s.desk.s.g.block i)=some i
  · have ne : j≠i := fun e=>no (e.symm ▸ si)
    have mj := (congrArg s.mark eq).trans mb
    have q := p j i cj mj ne
    obtain ⟨off,nd⟩ := List.nodup_cons.mp q.nd
    obtain ⟨k,m,_,top⟩ := h.ports.top _ _ mb
    dsimp only
    have out := (signedNotes.reversed mb xs).2
    have part : (signedNotes s.desk s.mark xs).J j=xs j := by
      simp [signedNotes,mj,ne.symm]
    rw [out,part]
    have group (l : Nat) (ml : l∈xs j) := (q.group _ ml).trans eq
    exact ⟨q.here,portFromWord nd q.here q.only
      (q.traces h.escrow.toNetwork h.armed.ready.table mj),
      group,fun _ ml m=>off ((List.mem_singleton.mp m) ▸ ml),
      .inr ⟨_,⟨k,m,paid _ m,rfl⟩,fun _ ml=>(top _ (q.axis ml)).mpr
        ⟨group _ ml,fun e=>off (e ▸ ml)⟩,fun _ mj yes=>by
          obtain rfl := List.mem_singleton.mp mj
          exact Bool.false_ne_true (((h.escrow.marks _ _ mb).2.2 _ m).symm.trans yes)⟩⟩
  have gate := h.otherGate si pr cj eq no mb
  have same : (signedNotes s.desk s.mark xs).J j=[j] := by
    cases key : s.mark (s.desk.s.g.block i) with
    | none => simp [signedNotes,eq,key]
    | some b =>
      have ne : b≠i := fun e=>mb (key.trans (congrArg some e))
      have e := gate.trans (h.gateOfOther si pr key ne)
      simp [signedNotes,eq,key,e.symm]
  have enter := (p.ports h (.paid h.ports paid)).enter i r si pr
  dsimp only
  rw [same]
  refine ⟨List.mem_cons_self,ParityGrowth.onePort _ _ List.mem_cons_self
    (fun _ _ _ _ hi _=>List.mem_singleton.mp hi),?_,?_,.inl
      (fun _ _ l r=>(List.mem_singleton.mp l).trans (List.mem_singleton.mp r).symm)⟩
  · intro l ml
    obtain rfl := List.mem_singleton.mp ml
    exact eq
  intro l ml
  rw [List.mem_singleton.mp ml,gate]
  exact (enter.2.2.2 _ enter.1).2.1

#print axioms Station.single
#print axioms lock
#print axioms replace
end WordReserve
end PortChart.Exit

