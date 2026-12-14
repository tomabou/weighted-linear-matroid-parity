import TicketAtlas
import RouteDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Transport the actual parent walk, both arms and the executable scan.
Only senders are used to compare block names. The dual check itself
agrees everywhere, including pairs outside the active axes.
-/
namespace TicketPath
open Lean.Grind ParityCode ParityExplore ParitySenderTrack ParitySenderPair
  ParitySenderScan TicketAtlas

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  (w : Packet.Ticket u sc)

theorem climbEq (n : Nat) {i : Nat} (si : w.p.g.role i = .plus) (xs : List Nat) :
    climb (units w) n i xs = climb w.p.units n i xs := by
  induction n generalizing i xs with
  | zero => rfl
  | succ n ih =>
    rw [climb,climb,block w (sender w si)]
    rw [show (units w).prev = w.p.units.prev from rfl]
    cases eq : w.p.units.prev (w.p.g.block i) with
    | none => rfl
    | some j => exact ih (w.p.units.parent i j si eq).1 _

theorem trackEq {i : Nat} (si : w.p.g.role i = .plus) :
    track (units w) i = track w.p.units i := by
  rw [track,track,block w (sender w si),climbEq w _ si]
  rfl

theorem rootEq {i : Nat} (si : w.p.g.role i = .plus) :
    root (units w) i = root w.p.units i := by
  rw [root,root,trackEq w si]
  exact block w (sender w (start (generated w.p.units si).2))

theorem pathEq {i j : Nat} (si : w.p.g.role i = .plus) (sj : w.p.g.role j = .plus) :
    path (atlas w) i j = path w.p.atlas i j := by
  simp only [path,ParitySenderTrack.run,trackEq w si,trackEq w sj]
  rfl

theorem slotEq (pts : List Nat) (i : Nat) :
    slot (atlas w) pts i = slot w.p.atlas pts i := by
  have role : (g w).role = w.p.g.role := rfl
  have keyEq : ParitySenderScan.key (units w) = ParitySenderScan.key w.p.units := rfl
  have wantedEq : wanted (units w) = wanted w.p.units := rfl
  have shift : (atlas w).shift = w.p.atlas.shift := rfl
  by_cases si : w.p.g.role i = .plus
  · cases h : pts.find? (wanted w.p.units (w.p.atlas.shift - ParitySenderScan.key w.p.units i)) with
    | none => simp [slot,role,keyEq,wantedEq,shift,si,h]
    | some j =>
      have accepted := List.find?_some h
      have sj : w.p.g.role j = .plus := (_root_.of_decide_eq_true accepted).1
      simp [slot,role,keyEq,wantedEq,shift,si,h,block w (sender w si),block w (sender w sj)]
  · simp [slot,role,si]

theorem checkEq (a : RouteDual.Agree w.p (s w)) {D E : List Nat}
    (d : (w.p.D++w.p.U).Perm D) (e : (w.p.E++w.p.W).Perm E) :
    check (RouteDual.dual a d e) = check w.p.dual := by
  have nd : ∀ i ∈ w.p.B ++ D, i ∉ w.p.N ++ E := by
    have h := dis w.hit.valid
    simp only [X,Y,List.mem_append,d.mem_iff,e.mem_iff] at h ⊢
    exact h
  funext ⟨i,j⟩
  apply Bool.eq_iff_iff.mpr
  exact (test _ nd).trans (test w.p.dual (dis w.hit.valid)).symm

theorem found (a : RouteDual.Agree w.p (s w)) {D E : List Nat}
    (d : (w.p.D++w.p.U).Perm D) (e : (w.p.E++w.p.W).Perm E) :
    ParitySenderScan.find (atlas w) (RouteDual.dual a d e) w.p.pts = meet w.p := by
  rw [meet,ParitySenderScan.find,ParitySenderScan.find,queries,queries,
    funext (slotEq w w.p.pts),checkEq w a d e]

#print axioms climbEq
#print axioms trackEq
#print axioms rootEq
#print axioms pathEq
#print axioms slotEq
#print axioms checkEq
#print axioms found
end TicketPath
