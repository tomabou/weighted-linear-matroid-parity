import WordPriceAuxStart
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


open WordRelative.Source
variable {table : TensorBlocks.Table}

def boundAux (u : Input F P) :=
  let S := scale u
  let n := 2*grand u
  let M := top S (9*S) (steps u)
  let H := ceiling S n (9*S) (6*S) (steps u)
  H + M + M + slack n S + S

theorem boundPaid (p : Paid table sc u x D t) (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal) :
    ClockSafe (aux sc) (boundAux u) x.line x.book := by
  have ok := seeded (show Reach table sc u x from ⟨_,_,p⟩)
  obtain ⟨g,a⟩ := (auxChain p ok).sized (auxStart big even legal ok)
  have v := p.valid.1.state.mounted.st
  have h : t ≤ steps u := by
    have := p.total
    unfold quota at this
    unfold steps;omega
  have b : top (scale u) (9*scale u) t ≤ top (scale u) (9*scale u) (steps u) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have c : ceiling (scale u) (2*grand u) (9*scale u) (6*scale u) t ≤
      ceiling (scale u) (2*grand u) (9*scale u) (6*scale u) (steps u) :=
    Nat.add_le_add_left (Nat.mul_le_mul h (fee_mono b)) _
  have z := g.total.bank v a.safe g.origin
  refine ⟨⟨fun _ m => (g.total.raw g.origin m).mono ?_,fun _ m => (z.face _ m).mono ?_,
    fun _ m => (g.stored _ m).mono ?_⟩,g.origin.mono ?_,fun _ m => (a.sent _ m).mono ?_⟩ <;>
    unfold boundAux <;> dsimp only <;> omega

theorem auxSafe (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (re : Reach table sc u x) : ClockSafe (aux sc) (boundAux u) x.line x.book :=
  let ⟨_,_,p⟩ := re; boundPaid p big even legal

def auxWidth (u : Input F P) := 32*(5*grand u+6)

theorem auxRoom (u : Input F P) :
    WordRAM.Small (auxWidth u) (32*boundAux u) := by
  let b := 5*grand u+6
  have p : 0<b := by unfold b;omega
  have t : b<2^b := Nat.lt_two_pow_self
  have q : 32<2^b := by
    have a := Nat.pow_le_pow_right (n:=2) (by decide) (show 6≤b by unfold b;omega)
    omega
  have small (i : Nat) (le : i<2^b) : Bound b i 1 := by unfold Bound;rw [Nat.pow_one];exact le
  have oo := small 1 (by omega)
  have tw := small 2 (by omega)
  have th := small 3 (by omega)
  have fr := small 4 (by omega)
  have sx := small 6 (by omega)
  have ei := small 8 (by omega)
  have ni := small 9 (by omega)
  have hg := small 32 q
  have g := small (grand u) (Nat.lt_trans (by unfold b;omega : grand u < b) t)
  have m := small u.m (Nat.lt_trans (by unfold b grand;omega : u.m<b) t)
  have v : scale u < 2^b := by
    unfold scale
    rw [show 32=2^5 by decide,←Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by unfold b;omega)
  have s := small (scale u) v
  have n := tw.mul g
  have c : Bound b (steps u) 5 := (m.mul ((hg.mul g).add oo p)).add oo p
  have a := s.add s p
  have slack := (a.add (n.mul a) p).add (th.mul s) p
  have M := (ni.mul s).add (c.mul (ei.mul s)) p
  have fee := (tw.mul (M.add slack p)).add (n.mul (M.add (fr.mul s) p)) p
  have H := (sx.mul s).add (c.mul fee) p
  have total := hg.mul ((((H.add M p).add M p).add slack p).add s p)
  unfold WordRAM.Small auxWidth
  rw [Nat.mul_comm 32 (5*grand u+6),Nat.pow_mul]
  exact total.raise (by decide)

theorem linearAux (legal : u.Legal) : auxWidth u ≤ 512*u.n := by
  obtain ⟨p,q,_⟩ := legal
  unfold auxWidth grand count
  unfold Input.n at q ⊢
  omega

#print axioms auxSafe
#print axioms auxRoom
#print axioms linearAux
end WordSize
