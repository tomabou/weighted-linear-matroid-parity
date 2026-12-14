import BoardPageMotion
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

open Reopen.Gauge

namespace Archive
variable (p : Archive u s w routes storage) (h : Station sc u s w)
include p

include h
theorem fuseAt (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b))
    (post : Station sc u (s.fuseAt i j t b) (w.fuse s i j t b))
    (cab : Cabinet (s.fuseAt i j t b) (w.fuse s i j t b)) :
    Archive u (s.fuseAt i j t b) (w.fuse s i j t b) (Stack.update s w routes)
      (writeVolume s w t storage) := by
  let c := s.desk.indexedFork i j
  let v := h.armed.ready
  have f := v.live.forkRead hit same
  have legal := v.live.routed v.active hit f
  have paid := period.atMeet v.live hit
  rw [Stack.update,writeVolume,hit]
  unfold Frontline.fuseAt Books.fuse at post cab ⊢
  dsimp only at post cab ⊢
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ =>
    obtain ⟨r,st⟩ := h.plain.normal v.live f (v.live.found hit).2.2
    exact p.folded h top period hit f st fr post cab
  | scrub direct _ => exact (p.scrub h (scrubEntry v.active route direct) direct paid).elsewhere s.desk c
  | swing turn _ _ => exact (p.swing h (Desk.swingRead route) turn paid).elsewhere s.desk c

theorem next (top : Topology w) (period : Season s w) (e : s.next=some z)
    (post : Station sc u z (w.next s)) (cab : Cabinet z (w.next s)) :
    Archive u z (w.next s) (Stack.update s w routes) (updateVolume s w storage) := by
  unfold Frontline.next at e
  unfold Books.next at post cab ⊢
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some pair =>
      obtain ⟨i,j⟩ := pair
      simp only [q,Option.some.injEq] at e
      subst z
      have v := h.armed.ready.live
      obtain ⟨_,_,idle,_,edge⟩ := v.discovered q
      rw [Stack.update,updateVolume,writeVolume,m]
      exact p.awake h (Shelf.places v.sparse edge).2 idle i
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      rw [m] at post cab
      exact p.fuseAt h top period m same (s.desk.fresh _) post cab
    simp [same] at e


#print axioms fuseAt
#print axioms next
end Archive
end PortChart.Exit
