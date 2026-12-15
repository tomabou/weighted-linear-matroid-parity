import PortWordUnary
import PortWordClock
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Executable signed diary updates for the local chart. All decisions
depend on the actual response, and no history list or prescribed path
is an argument to the constructor. -/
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


def editWords (s : Frontline F P) (i j t : Nat) (xs : Nat→List Nat) :=
  let c := s.desk.indexedFork i j
  match s.desk.route s.mark c with
  | .fuse => signedInscribe s.desk s.mark c t xs
  | _ => xs

def amend (s : Frontline F P) (xs : Nat→List Nat) :=
  match s.desk.meet with
  | some (i,j) => editWords s i j s.desk.vacant xs
  | none => xs

def transcribe : Nat → Frontline F P → (Nat→List Nat) → (Nat→List Nat)
  | 0,_,xs => xs
  | n+1,s,xs => match s.next with
    | none => xs
    | some z => transcribe n z (amend s xs)

structure SignedDiary (u : Input F P) (s : Frontline F P) (w : Books P)
    (xs : Nat→List Nat) : Prop where
  cabinet : Cabinet s w
  season : Season s w
  stock : WordStock u s w xs

namespace WordStock
variable (p : WordStock u s w xs) (h : Station sc u s w)
include p h

omit [DecidableEq P] in
theorem trunk (r : Way h.armed.ready.live.family i L j) :
    Occupies u w (L.flatMap (fun y=>(signedNotes s.desk s.mark xs).I y ++
      (signedNotes s.desk s.mark xs).J y)) := by
  induction r with
  | last => intro i m;exact nomatch m
  | next m e _ ih => exact (p.ordinal h m e).append ih

omit [DecidableEq P] in
theorem arm (si : s.desk.s.g.role i=.plus) :
    Occupies u w ((signedNotes s.desk s.mark xs).armAt s.desk i) := by
  have v := h.armed.ready.live
  obtain ⟨root,way⟩ := generated v.family si
  rw [Diary.armAt,v.trackRead si]
  apply Occupies.append _ (p.trunk h way)
  have begin := ParitySenderTrack.start way
  have m := h.plain.root _ begin root
  simp only [signedNotes,m]
  intro j mj
  obtain rfl := List.mem_singleton.mp mj
  exact ⟨_,List.mem_singleton_self _,h.barePoint begin m (v.live begin) rfl,fun _ _ e=>e⟩

theorem fuseAt (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    WordStock u (s.fuseAt i j t b) (w.fuse s i j t b) (editWords s i j t xs) := by
  let c := s.desk.indexedFork i j
  let v := h.armed.ready
  have f := v.live.forkRead hit same
  have legal := v.live.routed v.active hit f
  have paid := period.atMeet v.live hit
  unfold Frontline.fuseAt Books.fuse editWords
  dsimp only
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ => exact p.folded h top period hit f fr
  | scrub direct _ => exact p.scrub h (scrubEntry v.active route direct) direct paid
  | swing turn _ _ => exact p.swing h (Desk.swingRead route) turn paid

theorem next (top : Topology w) (period : Season s w) (e : s.next=some z) :
    WordStock u z (w.next s) (amend s xs) := by
  unfold Frontline.next at e
  unfold Books.next amend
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
      exact p.awake h (Shelf.places v.sparse edge).2 idle i
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [if_pos same,Option.some.injEq] at e
      subst z
      exact p.fuseAt h top period m same (s.desk.fresh _)
    simp [same] at e

end WordStock

namespace SignedDiary
omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem empty (h : Station sc u s w) (e : w.cs=[]) : SignedDiary u s w xs :=
  ⟨Cabinet.empty e,Season.fromPaid (by intro k m;rw [e] at m;contradiction),
    WordStock.empty h.ports e⟩

variable (p : SignedDiary u s w xs) (h : Station sc u s w)
include p h

theorem atMeet (hit : s.desk.meet=some (i,j)) :
    let d := signedNotes s.desk s.mark xs
    w.paidAll ∧ Cards u s w d ∧ Occupies u w (d.walk s.desk i j) := by
  have v := h.armed.ready.live
  obtain ⟨_,mi,mj⟩ := (v.found hit).1
  exact ⟨p.season.atMeet v hit,p.stock.words.atMeet h p.season p.cabinet hit,
    (p.stock.arm h mi).append (p.stock.arm h mj)⟩

theorem fuseAt (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    SignedDiary u (s.fuseAt i j t b) (w.fuse s i j t b) (editWords s i j t xs) :=
  ⟨p.cabinet.fuseAt h hit same fr,p.season.clip h hit same fr,
    p.stock.fuseAt h p.cabinet.top p.season hit same fr⟩

theorem next (e : s.next=some z) : SignedDiary u z (w.next s) (amend s xs) :=
  ⟨p.cabinet.next h e,p.season.next h e,p.stock.next h p.cabinet.top p.season e⟩

theorem loop (n : Nat) :
    SignedDiary u (Frontline.loop n s).last (Books.loop n s w) (transcribe n s xs) := by
  induction n generalizing s w xs with
  | zero => exact p
  | succ n ih =>
    rw [Frontline.loop,Books.loop,transcribe]
    cases e : s.next with
    | none => exact p
    | some z => exact ih (p.next h e) (h.next e).1

theorem run :
    SignedDiary u s.run.last (w.run s) (transcribe (2*s.width+2) s xs) := p.loop h _

#print axioms atMeet
#print axioms fuseAt
#print axioms next
#print axioms run
end SignedDiary
end PortChart.Exit

