import PortChartInk
import PortChartSweepCarry

/-!
# Unconditional route data throughout the physical forward search

Only the previous words, selected endpoint labels and current active
blocks are read at a structural event. Top-down sweeps and positive
clock steps do not change the stored words at all.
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

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {z : Frontline F P}

theorem Wards.sweep (p : Wards u s.desk s.mark w xs)
    (trail : Sweeper.Pass sc u w s L z) : Wards u z.desk z.mark w xs := by
  obtain ⟨book,mark,_,axis,_⟩ := trail.structural
  have same : w.wires z.desk = w.wires s.desk := by
    unfold Books.wires
    congr 1
    funext j k
    apply propext
    have fixed (tie : sep w.sets w.q w.cs j k=w.p j+w.p k) :
        Touch z.desk.shelf.M j k ↔ Touch s.desk.shelf.M j k := by
      have rev : sep w.sets w.q w.cs k j=w.p k+w.p j := by
        rw [ParityTight.sep_symm,AddCommMonoid.add_comm];exact tie
      rw [Touch,Touch,trail.tight tie,trail.tight rev]
    exact ⟨fun e=>⟨(fixed e.2).mp e.1,e.2⟩,fun e=>⟨(fixed e.2).mpr e.1,e.2⟩⟩
  intro i b si mb
  rw [book] at si
  rw [mark,book] at mb
  have q := p i b si mb
  exact ⟨q.here,q.nd,by rw [axis];exact q.axis,by rw [book];exact q.group,
    q.whole,by rw [same];exact q.only⟩

variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
def pencil (s : Frontline F P) (_ : Books P) (xs : Nat→List Nat) :=
  match s.desk.meet with
  | none => xs
  | some (i,j) => inscribe s.desk s.mark (s.desk.indexedFork i j) s.desk.vacant xs

theorem Wards.step (p : Wards u s.desk s.mark w xs) (h : OpenPhase sc u s w)
    (season : Season s w) (cl : Sweeper.Clear s) (step : s.next=some z) :
    Wards u z.desk z.mark (w.next s) (pencil s w xs) := by
  have v := h.base.armed.ready.live
  unfold Frontline.next at step
  unfold Books.next pencil
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst z
      obtain ⟨_,_,idle,_,hit⟩ := v.discovered e
      exact p.awake h.base h.forward (Shelf.places v.sparse hit).2 idle i
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst z
      let c := s.desk.indexedFork i j
      let t := s.desk.vacant
      let how := s.desk.route s.mark c
      have resp : how=.fuse := (cl.structural h m eq).1
      change Wards u (how.apply s.desk c t (t+1)) (how.next s.desk c (t+1) s.mark)
        (w.respond s.desk c t (t+1) how) (inscribe s.desk s.mark c t xs)
      rw [resp]
      exact p.folded h.base h.forward season m (v.forkRead m eq) (s.desk.fresh c)
    simp [eq] at step

def inkwell (u : Input F P) (s : Frontline F P) (w : Books P) (xs : Nat→List Nat) :=
  Wards u s.desk s.mark w xs

theorem trackWords (sc : Scalars P) (u : Input F P) :
    Sweeper.Hook sc u pencil (inkwell u) :=
  ⟨fun base _ season p _ _ pos=>Wards.clock p base.base season base.forward pos,
    fun base _ season p clear step=>Wards.step p base season clear step,
    fun _ _ _ p trail=>Wards.sweep p trail⟩

open Sweeper
def transcript (sc : Scalars P) (s : Frontline F P) (w : Books P)
    (xs : Nat→List Nat) : Diary :=
  let z := solve sc s w
  notes z.1.desk z.1.mark (record pencil sc (3*s.width) s w xs)

theorem Wards.transcriptReady (p : Wards u s.desk s.mark w xs) (h : OpenPhase sc u s w)
    (cl : Clear s) (cab : Cabinet s w) (paid : w.paidAll) :
    let z := solve sc s w
    let d := transcript sc s w xs
    Cards u z.1 z.2 d ∧ z.2.paidAll ∧ Wards u z.1.desk z.1.mark z.2
      (record pencil sc (3*s.width) s w xs) := by
  obtain ⟨_,_,_,trail,_,_,_,_,last,_,_⟩ := solveOk h cl
  have q := carry (x:=xs) (trackWords sc u) h cl cab paid p
  exact ⟨Wards.cards q last.base last.forward (trail.cabinet cab),trail.paid h paid,q⟩

#print axioms Wards.sweep
#print axioms Wards.step
#print axioms trackWords
#print axioms Wards.transcriptReady
end PortChart.Exit
