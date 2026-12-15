import PortLatchedLocal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The replacement request needs the top of its own block, never an
unrelated top. A cut selected by an immediate recut therefore needs
only the payments inherited from the strict children of the old cut. -/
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


namespace WordReserve
variable (p : WordReserve u s w xs) (h : Turnstile sc u s w)
include p h

theorem openLock (paid : UnderPaid s w c)
    (inside : s.desk.s.g.block i∈c.keys s.desk.s.g.block) (si : s.desk.s.g.role i=.plus) :
    Branch.Lock (w.wires s.desk) ((signedNotes s.desk s.mark xs).J i) := by
  by_cases e : (signedNotes s.desk s.mark xs).J i=[i]
  · rw [e]
    exact .inl (fun _ _ l r=>(List.mem_singleton.mp l).trans (List.mem_singleton.mp r).symm)
  cases mb : s.mark (s.desk.s.g.block i) with
  | none => exact False.elim (e (by simp [signedNotes,mb]))
  | some b =>
    have ne : b≠i := by intro z;subst b; exact e (by simp [signedNotes,mb])
    simp only [signedNotes,mb,if_neg ne]
    obtain ⟨k,m,pos,top⟩ := h.paidHere paid inside mb
    have word := p.openOutward h si mb ne
    exact .inr ⟨_,⟨k,m,pos,rfl⟩,fun j mj=>(top _ (word.axis mj)).mpr
      ⟨word.group _ mj,fun eq=>(List.nodup_cons.mp word.nd).1 (eq ▸ mj)⟩⟩

/- The requested word is the outgoing side of the requested *label*,
even if that label is not currently sending. -/
theorem openReplace (paid : UnderPaid s w c)
    (inside : s.desk.s.g.block i∈c.keys s.desk.s.g.block) (si : s.desk.s.g.role i=.plus)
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
    obtain ⟨k,m,pos,top⟩ := h.paidHere paid inside mb
    dsimp only
    have out := (signedNotes.reversed mb xs).2
    have part : (signedNotes s.desk s.mark xs).J j=xs j := by
      simp [signedNotes,mj,ne.symm]
    rw [out,part]
    have group (l : Nat) (ml : l∈xs j) := (q.group _ ml).trans eq
    exact ⟨q.here,portFromWord nd q.here q.only
      (q.traces h.escrow.toNetwork h.table mj),
      group,fun _ ml m=>off ((List.mem_singleton.mp m) ▸ ml),
      .inr ⟨_,⟨k,m,pos,rfl⟩,fun _ ml=>(top _ (q.axis ml)).mpr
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
  have enter := (p.openPorts h paid).enter i r si pr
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


noncomputable def openAtlas (p : WordReserve u s w xs) (h : Turnstile sc u s w) (paid : UnderPaid s w c) :=
  h.corner.bookAtlas (h.escrow.latchWindow h.corner h.shield.openEdges)
    (p.openPorts h paid)

theorem openRequest (paid : UnderPaid s w c) (fork : Fork h.corner.family x y c)
    (st : s.desk.s.before c=some r) (keep : s.desk.s.keep c i) :
    Branch.SignedRequest (p.openAtlas h paid) c i ((signedNotes s.desk s.mark xs).J i) := by
  refine ⟨keep.2.1,fun si=>⟨p.openLock h paid keep.2.1 si,?_⟩,h.single fork st keep,?_⟩
  · intro j mj
    cases pr : s.desk.s.prev (s.desk.s.g.block i) with
    | some r => exact ((p.openPorts h paid).enter i r si pr).2.2.2 j mj |>.2.2
    | none =>
      have pp : s.desk.s.before c=none := (fork.chamber keep.2.1 pr).2.2
      exact False.elim (Option.some_ne_none _ (st.symm.trans pp))
  intro no j seen eq
  obtain ⟨l,a⟩ := seen.parent
  exact p.openReplace h paid seen.inside seen.live a keep.1 eq.symm no


#print axioms openLock
#print axioms openReplace
#print axioms openRequest
end WordReserve
end PortChart.Exit
