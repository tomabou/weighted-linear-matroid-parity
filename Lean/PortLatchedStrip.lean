import PortLatchedView
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Signed chamber itineraries on an unsealed fork remain unions of
complete collars. This argument differs from edge copying: it tracks
each real and auxiliary pair and a real witness for its incidence. -/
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


theorem Turnstile.strip (h : Turnstile sc u s w) (xs : Nat→List Nat)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (cj : s.desk.s.candidate j=true) :
    Strip s xs i (stripFor s.desk (signedNotes s.desk s.mark xs) j i) := by
  have v := h.corner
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


theorem Strip.openValid (q : Strip s xs i L) (p : WordReserve u s w xs) (h : Turnstile sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    CutPiece u s w i L := by
  have v := h.corner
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


namespace WordReserve
variable (p : WordReserve u s w xs) (h : Turnstile sc u s w)
include p h

theorem openWeft (ci : s.desk.s.candidate i=true)
    (q : Branch.Roll (h.corner.book.allUnits h.corner.unused) c L) :
    Weft u s w L (L.flatMap (stripFor s.desk (signedNotes s.desk s.mark xs) i)) := by
  induction L with
  | nil =>
    simp only [List.flatMap_nil]
    exact ⟨List.nil_subset _,List.nodup_nil,(fun _ m=>nomatch m),
      ⟨fun _ _=>iff_of_false (by simp) (by simp),Books.Visits.empty w⟩⟩
  | cons j l ih =>
    have a := q.all j List.mem_cons_self
    obtain ⟨r,pr⟩ := a.parent
    have e := (h.strip xs a.live pr ci).openValid p h a.live pr
    have nd := List.nodup_cons.mp q.nd
    have rest := ih ⟨nd.2,fun _ m=>q.all _ (List.mem_cons_of_mem _ m)⟩
    rw [List.flatMap_cons]
    refine ⟨?_,List.nodup_append.mpr ⟨e.nd,rest.nd,?_⟩,?_,e.whole.append rest.whole⟩
    · intro k mk
      exact (List.mem_append.mp mk).elim (fun m=>e.axis m) (fun m=>rest.axis m)
    · rintro k mk _ m rfl
      exact nd.1 ((e.group _ mk) ▸ rest.mask _ m)
    intro k mk
    rcases List.mem_append.mp mk with car|tail
    · exact List.mem_cons.mpr (.inl (e.group _ car))
    exact List.mem_cons_of_mem _ (rest.mask _ tail)


end WordReserve

namespace WordStock
variable (p : WordStock u s w xs) (h : Turnstile sc u s w)
include p h

theorem openOccupies (q : Strip s xs i L) (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    Occupies u w L := by
  cases q with
  | bare mb eq =>
    subst L
    intro j m
    refine ⟨j,m,?_,fun _ _ e=>e⟩
    have v := h.corner
    have gate := v.book.entrance si pr
    rcases List.mem_cons.mp m with rfl|m
    · exact h.barePoint si mb (v.bound _ gate.1) gate.2
    obtain rfl := List.mem_singleton.mp m
    exact h.barePoint si mb (v.live si) rfl
  | word b j mb cj ne key perm =>
    exact (p j b (.inl cj) ((congrArg s.mark key).trans mb) ne).2.permuted perm


theorem openLoad (ci : s.desk.s.candidate i=true)
    (q : Branch.Roll (h.corner.book.allUnits h.corner.unused) c L) :
    Occupies u w (L.flatMap (stripFor s.desk (signedNotes s.desk s.mark xs) i)) := by
  apply Occupies.flat
  intro j mj
  have a := q.all j mj
  obtain ⟨r,pr⟩ := a.parent
  exact p.openOccupies h (h.strip xs a.live pr ci) a.live pr


#print axioms openOccupies
#print axioms openLoad
end WordStock
#print axioms Turnstile.strip
#print axioms Strip.openValid
#print axioms WordReserve.openWeft
end PortChart.Exit
