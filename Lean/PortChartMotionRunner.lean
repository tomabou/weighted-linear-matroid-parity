import PortChartMotionFinite

/-! Bounded executable search to the next cross-root contact. The runner reads the current desk and owner array only. In a forward phase, any truncated run emits a strict count witness, so any certified ceiling on physical mutations discharges the fuel case. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]

structure OpenPhase (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) :
    Prop where
  base : Station sc u s w
  free : Free u s.desk s.mark
  forward : Forward s.desk s.mark
  even : u.m%2=0
  positive : 0<defect s.desk.shelf.B (graph u)

def Contact (s : Frontline F P) : Prop :=
  ∃ i j,s.desk.meet=some (i,j) ∧ s.desk.ancestorAt i≠s.desk.ancestorAt j

abbrev FramePair (F P : Type) := Frontline F P × Books P

def poll (sc : Scalars P) (s : Frontline F P) (w : Books P) : FramePair F P :=
  if s.next.isSome || s.desk.meet.isSome then (s,w)
  else match s.desk.timed none sc with
    | none => (s,w)
    | some δ => (s.shift δ,w.tick s.desk s.mark δ)

def chase (sc : Scalars P) : Nat → Frontline F P → Books P → FramePair F P
  | 0,s,w => poll sc s w
  | n+1,s,w =>
    let q := poll sc s w
    match q.1.next with
    | none => q
    | some z => chase sc n z (q.2.next q.1)

variable [LT P] [Std.LawfulOrderLT P]
namespace OpenPhase

theorem actual {T : TensorBlocks.Table} {program : Cmd} {D : Job F P} {x : Ctrl F P}
    (h : PortWeighted.Started T program D x) :
    OpenPhase D.sc D.u (PortLaunch.frontline D.u D.sc T x) (initial D.u x) := by
  obtain ⟨st,forward⟩ := stationStart h
  refine ⟨st,fun _ _ _=>rfl,forward,D.even,?_⟩
  have q := (PortLaunch.startCost h).2.1
  have large := D.start.large
  change 0<defect (PortLaunch.desk D.u D.sc T x).shelf.B (ordinary D.u++units D.u)
  omega

variable (h : OpenPhase sc u s w)
include h

theorem keep (q : Journey sc u s w z u₁) : OpenPhase sc u z u₁ :=
  ⟨q.after h.base,q.free h.free,q.forward h.forward,h.even,by rw [q.basis];exact h.positive⟩

omit [LT P] [Std.LawfulOrderLT P] in
theorem pulse (closed : Closed s.desk.s.g s.desk.shelf.M) :
    ∃ δ,s.desk.timed none sc=some δ ∧ 0<δ ∧
      Counts sc u s w (s.shift δ) (w.tick s.desk s.mark δ) 0 ∧
      ¬Closed (s.shift δ).desk.s.g (s.shift δ).desk.shelf.M := by
  obtain ⟨d,t,p,_,op⟩ := h.base.uncapped h.free h.even h.positive closed h.forward
  have m : s.desk.timed (w.cap s.desk s.mark) sc=some d := by
    rw [Books.capFree h.forward,t]
  exact ⟨d,t,p,.move h.base closed m p,op⟩

theorem changed (op : ¬Closed s.desk.s.g s.desk.shelf.M) :
    s.next.isSome=true ∨ Contact s := by
  cases e : s.next with
  | some _ => exact .inl rfl
  | none =>
    rcases h.base.armed.ready.halt e with q|⟨i,j,m,ne,_⟩
    · exact False.elim (op q.2.2)
    exact .inr ⟨i,j,m,ne⟩

theorem click :
    let q := poll sc s w
    Counts sc u s w q.1 q.2 0 ∧ (q.1.next.isSome=true ∨ Contact q.1) := by
  dsimp only [poll]
  cases e : s.next with
  | some z =>
    have yes : (s.next.isSome || s.desk.meet.isSome)=true := by rw [e];rfl
    rw [e] at yes
    rw [ite_eq_left yes]
    exact ⟨.refl _ _,.inl (by change s.next.isSome=true;rw [e];rfl)⟩
  | none =>
    rcases h.base.armed.ready.halt e with ⟨m,_,closed⟩|⟨i,j,m,ne,_⟩
    · have no : (s.next.isSome || s.desk.meet.isSome)≠true := by rw [e,m];exact Bool.false_ne_true
      obtain ⟨d,t,_,q,op⟩ := h.pulse closed
      rw [e] at no
      rw [ite_eq_right no,t]
      exact ⟨q,(h.keep q.journey).changed op⟩
    have yes : (s.next.isSome || s.desk.meet.isSome)=true := by rw [e,m];rfl
    rw [e] at yes
    rw [ite_eq_left yes]
    exact ⟨.refl _ _,.inr ⟨i,j,m,ne⟩⟩

theorem track (n : Nat) :
    let q := chase sc n s w
    ∃ m,Counts sc u s w q.1 q.2 m ∧ m≤n ∧
      (Contact q.1 ∨ (m=n ∧ q.1.next.isSome=true)) := by
  induction n generalizing s w with
  | zero =>
    refine ⟨0,h.click.1,Nat.le_refl _,?_⟩
    exact h.click.2.elim (fun b=>.inr ⟨rfl,b⟩) Or.inl
  | succ n ih =>
    rw [chase]
    let q := poll sc s w
    have hop : Counts sc u s w q.1 q.2 0 := h.click.1
    cases e : q.1.next with
    | none =>
      have goal : Contact q.1 :=
        h.click.2.resolve_left (fun yes=>by change q.1.next.isSome=true at yes;rw [e] at yes;contradiction)
      simp only [show (poll sc s w).1.next=none from e]
      exact ⟨0,hop,Nat.zero_le _,.inl goal⟩
    | some z =>
      have step : Counts sc u s w z (q.2.next q.1) 1 :=
        hop.trans (.zero (h.keep hop.journey).base e)
      obtain ⟨m,walk,bound,stop⟩ := ih (h.keep step.journey)
      exact ⟨1+m,step.trans walk,by omega,stop.imp_right (fun a=>⟨by omega,a.2⟩)⟩

theorem arrive (n : Nat)
    (enough : ∀ z u₁ m,Counts sc u s w z u₁ m→m≤n) :
    let q := chase sc n s w
    Journey sc u s w q.1 q.2 ∧ OpenPhase sc u q.1 q.2 ∧ Contact q.1 := by
  let q := chase sc n s w
  obtain ⟨m,c,_,stop⟩ := h.track n
  have after : OpenPhase sc u q.1 q.2 := h.keep c.journey
  refine ⟨c.journey,after,stop.resolve_right ?_⟩
  rintro ⟨eq,more⟩
  obtain ⟨z,e⟩ := Option.isSome_iff_exists.mp more
  have bad := enough _ _ _ (c.trans (.zero after.base e))
  omega

#print axioms actual
#print axioms track
#print axioms arrive
end OpenPhase
end Exit
end PortChart
