import PortWordFocus
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Pointwise reconstruction of the old block traversals. Each occurrence
is exactly a bare line or a permutation of a single saved collar. -/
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


def stripFor (a : Desk F P) (d : Diary) (j i : Nat) :=
  Branch.inletFor a.s.g d.I j (d.J j) i ++ d.J i

def signedSpan (a : Desk F P) (d : Diary) (c : Cutout) (j : Nat) :=
  (Branch.choose a.s.g c j).flatMap (stripFor a d j)

/-- A purely extensional account of the chosen piece, also sufficient for
the separate work/occupation invariant. -/
inductive Strip (s : Frontline F P) (xs : Nat→List Nat) (i : Nat) (L : List Nat) : Prop
  | bare (free : s.mark (s.desk.s.g.block i)=none) (eq : L=[s.desk.s.entry i,i])
  | word (b j : Nat) (mb : s.mark (s.desk.s.g.block i)=some b)
      (cj : s.desk.s.candidate j=true) (dif : j≠b)
      (group : s.desk.s.g.block j=s.desk.s.g.block i) (perm : (b::xs j).Perm L)

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Station.strip (h : Station sc u s w) (xs : Nat→List Nat)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (cj : s.desk.s.candidate j=true) :
    Strip s xs i (stripFor s.desk (signedNotes s.desk s.mark xs) j i) := by
  have v := h.armed.ready.live
  have rev (l : Nat) : (i::xs l).Perm (xs l++[i]) := by
    change ([i]++xs l).Perm _
    exact List.perm_append_comm
  cases mb : s.mark (s.desk.s.g.block i) with
  | none =>
    apply Strip.bare mb
    unfold stripFor Branch.inletFor
    split
    · simp [signedNotes,mb]
    next no =>
      obtain ⟨off,eq⟩ := _root_.not_or.mp no
      have same : s.desk.s.g.block j=s.desk.s.g.block i :=
        (Classical.byContradiction eq).symm
      have gate := h.otherGate si pr cj same off (by simp [mb])
      simp only [signedNotes,same,mb]
      rw [gate]
      rfl
  | some b =>
    by_cases neg : b=i
    · subst b
      unfold stripFor Branch.inletFor
      split
      · have key := v.book.entrance si pr
        refine Strip.word i (s.desk.s.entry i) mb key.1 (h.entryDistinct si pr) key.2 ?_
        simpa [signedNotes,mb] using rev (s.desk.s.entry i)
      next no =>
        obtain ⟨off,eq⟩ := _root_.not_or.mp no
        have same : s.desk.s.g.block j=s.desk.s.g.block i :=
          (Classical.byContradiction eq).symm
        have ne : j≠i := fun e=>off (e.symm ▸ si)
        refine Strip.word i j mb cj ne same ?_
        simpa [signedNotes,mb,same,ne.symm] using rev j
    refine Strip.word b i mb (v.book.candidate si) (Ne.symm neg) rfl ?_
    unfold stripFor Branch.inletFor
    split
    · simp [signedNotes,mb,neg,h.gateOfOther si pr mb neg]
    next no =>
      obtain ⟨off,eq⟩ := _root_.not_or.mp no
      have same : s.desk.s.g.block j=s.desk.s.g.block i :=
        (Classical.byContradiction eq).symm
      have gate := h.otherGate si pr cj same off (fun e=>neg (Option.some.inj (mb.symm.trans e)))
      have jb := gate.trans (h.gateOfOther si pr mb neg)
      simp only [signedNotes,same,mb]
      simp [neg,jb]

structure CutPiece (u : Input F P) (s : Frontline F P) (w : Books P)
    (i : Nat) (L : List Nat) : Prop where
  axis : L⊆s.desk.shelf.axes
  nd : L.Nodup
  group : ∀j∈L, s.desk.s.g.block j=s.desk.s.g.block i
  whole : Bundle u w L

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Strip.valid (q : Strip s xs i L) (p : WordReserve u s w xs) (h : Station sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    CutPiece u s w i L := by
  have v := h.armed.ready.live
  cases q with
  | bare free eq =>
    subst L
    have gate := v.book.entrance si pr
    refine ⟨?_,by simp [h.entryDistinct si pr],?_,h.bareBundle si pr free⟩
    · intro j mj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mj
      rcases mj with rfl|rfl
      · exact v.bound _ gate.1
      exact v.live si
    intro j mj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mj
    rcases mj with rfl|rfl
    · exact gate.2
    rfl
  | word b j mb cj ne key perm =>
    have q := p j b cj ((congrArg s.mark key).trans mb) ne
    have owner := h.escrow.marks _ _ mb
    refine ⟨?_,perm.nodup_iff.mp q.nd,?_,⟨?_,q.whole.saved.perm perm⟩⟩
    · intro l ml
      rcases List.mem_cons.mp (perm.mem_iff.mpr ml) with rfl|m
      · exact owner.1
      exact q.axis m
    · intro l ml
      rcases List.mem_cons.mp (perm.mem_iff.mpr ml) with rfl|m
      · exact owner.2.1
      exact (q.group _ m).trans key
    intro e m
    rw [←perm.mem_iff,←perm.mem_iff]
    exact q.whole.real e m

#print axioms Station.strip
#print axioms Strip.valid
end PortChart.Exit

