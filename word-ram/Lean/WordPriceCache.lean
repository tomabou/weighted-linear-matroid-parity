import WordPriceWindow
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


def Raw (π : Axis (Lex P)) (M : Nat) (s : Desk F P) (w : Books P) :=
  ∀i∈s.shelf.axes, π.Small M (w.p i)

theorem faceMove (carry : Reprice u w v)
    (f : ∀ k∈w.cs,π.Small B (w.q k)) : ∀ k∈v.cs,π.Small B (v.q k) := by
  intro k m
  rcases carry.face k m with z|⟨m,eq⟩
  · rw [z];exact π.empty _
  rw [eq];exact f _ m

theorem Raw.folder (p : Raw π M s.desk w)
    (f : ∀ k∈w.cs,π.Small B (w.q k)) (len : w.cs.length≤n)
    (a : s.desk.Unsealed sc) (esc : Escrow sc u s.desk s.mark w)
    (plan : s.desk.s.Plan c t d)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t d)) :
    Raw π (M+n*B) (s.desk.clip c t d) (w.folder s.desk c t d) := by
  intro i m
  rcases Shelf.axisRead.mp m with old|⟨yes,e⟩
  · unfold Books.folder
    have h : π.Small (M+n*B) (install w.p s.desk.s.g.h (s.desk.tag c t d) i) := by
      rw [oldPrice fr old];exact (p i old).mono (by omega)
    split <;> exact h
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp yes
  obtain ⟨pos,_,_,_,eq⟩ := plan.incoming r hr
  have gate := (p r (a.live pos)).sub (depthFee (w:=w) (i:=r) len f)
  change π.Small _ (height w.sets w.cs w.p w.q r) at gate
  rw [←esc.ledger.prices _ (a.book.candidate pos)] at gate
  have fee : π.Small (M+n*B) (s.desk.s.g.h (s.desk.s.mouth c)) := by
    rw [show s.desk.s.g.h (s.desk.s.mouth c) = -s.desk.s.g.h r by grind only]
    exact gate.neg
  change i=t ∨ i=d at e
  rw [folder_value]
  split
  · exact fee.neg
  split
  · exact fee
  grind only

theorem Window.fuse (p : Window π M B s w) (len : w.cs.length≤n)
    (st : Station sc u s w) (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d)) :
    Window π (M+n*B) B (s.fuseAt i j t d) (w.fuse s i j t d) := by
  let c := s.desk.indexedFork i j
  let r := s.desk.route s.mark c
  have live := st.armed.ready.live
  have plan := live.book.plan (b:=live.family) rfl rfl (live.forkRead hit same) (live.free fr)
  have raw : Raw π (M+n*B) (r.apply s.desk c t d) (w.respond s.desk c t d r) := by
    cases r with
    | fuse => exact Raw.folder p.raw p.face len live.unsealed st.escrow plan fr
    | swing | scrub => exact fun _ m => (p.raw _ m).mono (by omega)
  have move := Reprice.respond (w:=w) (fun _ m => realAxis st m) fr r
  refine ⟨raw,faceMove move p.face,?_⟩
  intro x m
  rcases (observed (w:=w) fr r).2 x m with eq|⟨old,eq⟩
  · exact eq.symm ▸ raw x m
  exact (eq.symm ▸ p.history x old : π.Small M ((r.apply s.desk c t d).s.g.h x)).mono (by omega)

theorem Window.edit (p : Window π M B s w) (len : w.cs.length≤n)
    (st : Station sc u s w) (step : s.next=some z) :
    Window π (M+n*B) B z (w.next s) := by
  unfold Frontline.next at step
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst z
      simp only [Books.next,m]
      exact ⟨fun _ m => (p.raw _ m).mono (by omega),p.face,fun _ m => (p.history _ m).mono (by omega)⟩
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst z
      simp only [Books.next,m]
      exact p.fuse len st m eq (s.desk.fresh _)
    simp [eq] at step

#print axioms Window.edit
end WordSize

