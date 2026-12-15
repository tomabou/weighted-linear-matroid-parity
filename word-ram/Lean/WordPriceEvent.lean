import WordPriceBounds
import WordOrbit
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

open BoardCalendar BoardWalk RoundState RoundState.Rotor Reopen

theorem Bounds.reset (pre : Station sc u s w) (post : Station sc u z v)
    (base : Basis π S n s w) (later : Basis π S n z v)
    (b : Bounds π S n M H s w) (step : π.Small (3*S) (s.desk.s.origin - δ))
    (same : Reprice u (w.tick s.desk s.mark δ) v)
    (fix : Reissue (s.desk.bump δ) (w.tick s.desk s.mark δ) z v) :
    Bounds π S n (M+8*S) (H+fee S n M) z v := by
  have now := b.total.ticked pre base.safe step
  have bank := now.carry same
  have o : π.Small (3*S) z.desk.s.origin := by rw [fix.time];exact step
  refine ⟨by have := b.ws;omega,(bank.withdraw post later.safe o).mono (by omega),o.mono (by omega),?_⟩
  intro i m
  have g := bank.read post later.safe m
  rcases fix.heights i with x|x
  · rw [x];exact g.mono (by unfold fee slack;omega)
  rw [x]
  have k : π.Small (n*(M+4*S)) (depth (w.tick s.desk s.mark δ).sets (w.tick s.desk s.mark δ).q
      (w.tick s.desk s.mark δ).cs i) :=
    depthFee (w:=w.tick s.desk s.mark δ) base.cuts (fun j m => (now.face _ m).mono (by omega))
  exact (g.sub k).mono (by unfold fee slack;omega)

theorem Bounds.pull {storage : Nat→Nat→List Nat} {q : Pocket F P}
    {routes : Nat→List Nat} {l : Log F P}
    {old : RoundState sc u s w routes storage}
    (tr : old.Release l δ t d k q) (e : old.Trigger δ) (same : l.desk=s.desk)
    (cap : w.cap s.desk s.mark=some (δ+δ))
    (base : Basis π S n s w) (later : Basis π S n q.result.front q.result.book)
    (b : Bounds π S n M H s w) :
    Bounds π S n (M+8*S) (H+fee S n M) q.result.front q.result.book := by
  have h := old.mounted.st
  exact b.reset h tr.state.mounted.st base later (capped h base.safe base.sent cap)
    (Reprice.erase.trans (Reprice.retire tr.split)) (Reissue.release tr e same)

theorem Bounds.edit (h : Station sc u s w) (post : Station sc u z (w.next s))
    (base : Basis π S n s w) (later : Basis π S n z (w.next s))
    (b : Bounds π S n M H s w) (step : s.next=some z) :
    Bounds π S n (M+8*S) (H+fee S n M) z (w.next s) := by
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
      simp only [Books.next,m] at post later ⊢
      exact b.grow h post base later e
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst z
      exact b.join h post base later m (s.desk.fresh _) (by simp [Books.next,m])
    simp [eq] at step

variable {x y : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x}

theorem Bounds.event (paid : Rotor.Debit go D y E bill)
    (base : Basis π S n x.line x.book) (later : Basis π S n y.line y.book)
    (b : Bounds π S n M H x.line x.book) :
    Bounds π S n (M+8*S) (H+fee S n M) y.line y.book := by
  have h := go.state.mounted.st
  revert later
  have post := paid.after.state.mounted.st
  cases paid.event with
  | edit step _ => exact fun later => b.edit h post base later step
  | join hit _ fr _ => exact fun later => b.join h post base later hit fr rfl
  | rise _ hit => exact fun later => b.grow h post base later hit
  | pulse closed trail _ p =>
    obtain ⟨a,b',_,c,_⟩ := trail.structural
    have pre := (go.before closed).state.mounted.st
    exact fun _ => (b.change a b' c).clock pre (base.change a b' c) p.event.timed
  | @release δ _ _ _ _ _ _ _ trail _ same _ evt cap old _ =>
    obtain ⟨a,b',_,c,_⟩ := trail.structural
    exact fun later => (b.change a b' c).pull old evt same cap (base.change a b' c) later

#print axioms Bounds.event
end WordSize
