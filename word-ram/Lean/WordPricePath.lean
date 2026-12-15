import WordPriceEvent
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


theorem Bank.compact (b : Bank π S M u w) (even : u.m%2=0) (st : Station sc u s w) :
    Bank π S M u (Compact.accounts (span u) w) := by
  constructor
  · intro i m
    have g := b.real _ m
    have on := (Compact.Indexed.station st even).fixedBack (i:=i)
    have mi : i<span u := List.mem_range.mp (by rwa [←PortController.fullLabels u even])
    change π.Small M (w.p ((Compact.axis (span u) w).get i))
    rw [on mi];exact g
  intro k m
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
  change π.Small _ (w.q ((Compact.cut w).get ((Compact.cut w).put j)))
  rw [(Compact.cut w).decode]
  exact b.face _ mj

theorem Bounds.restart (r : x.harvest.Restart sc u x.routes)
    (base : Basis π S n x.line x.book)
    (later : Basis π S n (x.reenter sc u).line (x.reenter sc u).book)
    (b : Bounds π S n M H x.line x.book) :
    Bounds π S n (M+8*S) (H+fee S n M) (x.reenter sc u).line (x.reenter sc u).book := by
  have o := collision r.contact.phase.base r.contact.collision base.sent
  have bank := (b.total.bank r.contact.phase.base base.safe o).carry (Reprice.augmentation r.contact)
  have final := bank.compact r.present.even r.present.base
  have post := (Compact.ready r).present.base
  refine ⟨by have := b.ws;omega,(final.withdraw post later.safe o).mono (by omega),o.mono (by omega),?_⟩
  intro i m
  have cut : π.Small (n*(M+4*S)) (depth (x.reenter sc u).book.sets (x.reenter sc u).book.q
      (x.reenter sc u).book.cs i) :=
    depthFee (w:=(x.reenter sc u).book) later.cuts (fun j m => (final.face _ m).mono (by omega))
  exact ((final.read post later.safe m).sub cut).mono (by unfold fee slack;omega)

def top (S M T : Nat) := M + T*(8*S)
def ceiling (S n M H T : Nat) := H+T*fee S n (top S M T)

theorem fee_mono (e : M≤B) : fee S n M≤fee S n B := by
  have k := Nat.mul_le_mul_left n (Nat.add_le_add_right e (4*S))
  unfold fee;omega

theorem Bounds.enlarge (b : Bounds π S n M H s w) (h : H≤B) :
    Bounds π S n M B s w :=
  ⟨b.ws,b.total,b.origin,fun i m => (b.stored i m).mono h⟩

theorem Bounds.next (b : Bounds π S n (top S M T) (ceiling S n M H T) s w)
    (step : ∀ {B K}, Bounds π S n B K s w → Bounds π S n (B+8*S) (K+fee S n B) z v) :
    Bounds π S n (top S M (T+1)) (ceiling S n M H (T+1)) z v := by
  have inc : top S M (T+1)=top S M T+8*S := by unfold top;rw [Nat.succ_mul];omega
  rw [inc]
  apply (step b).enlarge
  have e := fee_mono (n:=n) (S:=S) (show top S M T≤top S M (T+1) by omega)
  have prod := Nat.mul_le_mul_left T e
  unfold ceiling
  rw [Nat.succ_mul]
  omega

inductive Chain (sc : Scalars P) (u : Input F P) (π : Axis (Lex P)) (S n : Nat) :
    Sheet F P → Sheet F P → Nat → Prop where
  | base {x : Sheet F P} (b : Basis π S n x.line x.book) : Chain sc u π S n x x 0
  | debit {x y z : Sheet F P} {go : Rotor.Ready sc u y} {D E : PortLedger.Record} {bill : Bill} {T : Nat}
      (prev : Chain sc u π S n x y T) (paid : Rotor.Debit go D z E bill)
      (b : Basis π S n z.line z.book) : Chain sc u π S n x z (T+1)
  | renew {x y : Sheet F P} {T : Nat} (prev : Chain sc u π S n x y T)
      (r : y.harvest.Restart sc u y.routes)
      (b : Basis π S n (y.reenter sc u).line (y.reenter sc u).book) :
      Chain sc u π S n x (y.reenter sc u) (T+1)

theorem Chain.sized (p : Chain sc u π S n x y T)
    (start : Bounds π S n M H x.line x.book) :
    Bounds π S n (top S M T) (ceiling S n M H T) y.line y.book ∧ Basis π S n y.line y.book := by
  induction p with
  | base b => exact ⟨by simpa only [top,ceiling,Nat.zero_mul,Nat.add_zero] using start,b⟩
  | debit _ paid b ih => exact ⟨ih.1.next (fun v => v.event paid ih.2 b),b⟩
  | renew _ r b ih => exact ⟨ih.1.next (fun v => v.restart r ih.2 b),b⟩

theorem Chain.add (p : Chain sc u π S n e x T) (step : WordOrbit.Path go D y E bs)
    (supply : ∀ {q : Sheet F P} {J : PortLedger.Record} {tail : List Bill},
      WordOrbit.Path go D q J tail → Basis π S n q.line q.book) :
    Chain sc u π S n e y (T+bs.length) := by
  induction step generalizing T with
  | nil => exact p
  | @cons a b c d e f g h bs paid rest ih =>
    have v := p.debit paid (supply (.cons paid .nil))
    rw [List.length_cons,show T+(bs.length+1)=T+1+bs.length by omega]
    exact ih v (fun tail => supply (.cons paid tail))

#print axioms Bounds.restart
#print axioms Chain.sized
#print axioms Chain.add
end WordSize

