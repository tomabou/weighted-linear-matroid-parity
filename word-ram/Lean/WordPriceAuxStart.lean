import WordPriceAux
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

open PortController SinglePortStart PortChart PortEvent PortPivot ParityMachine ParityRectRun
open WordRelative.Source
variable {table : TensorBlocks.Table}

theorem auxSeed (J : Job F P) : Seed (aux J.sc) (scale J.u) J := by
  have weight (i : Nat) (m : i<grand J.u) :
      (aux J.sc).Whole (32^i) (pairPrice J.x i) := by
    apply taggedWhole (r:=(32:Int)^i)
    · exact PortLaunch.taggedPair J m
    · rw [Int.natAbs_pow];exact Nat.le_refl _
  constructor
  · intro i m
    have le := Nat.pow_le_pow_right (n:=32) (by decide) m
    rw [Nat.pow_succ] at le
    exact (weight i m).small.mono (by unfold scale;omega)
  intro r m
  have yes : count J.u+r < grand J.u := by unfold grand;omega
  exact (weight _ yes).mono (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt yes))

theorem auxStart (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good table sc u (boot table sc u)) :
    Bounds (aux sc) (scale u) (2*grand u) (9*scale u) (6*scale u)
      (seed ok).x.line (seed ok).x.book := by
  obtain ⟨x,h,y,j,tr,room,pc,fresh⟩ := fullStart table PriceBank.program 4 [] sc legal even big PriceBank.uniform
  rw [List.append_nil] at tr
  have e : boot table sc u=y := atEnd tr (stopAt sc u pc) room
  let J := fromResume table h legal even
  have eq : (seed ok).x=initialSheet table sc u (WordRelative.trim J y) := by
    change initialSheet table sc u (clean u (boot table sc u))=_
    rw [e];rfl
  rw [eq]
  exact (auxSeed J).start (WordRelative.normalized (PortWeighted.started pc fresh)) _

theorem auxChain (p : Paid table sc u x D t)
    (ok : Good table sc u (boot table sc u)) :
    WordSize.Chain sc u (aux sc) (scale u) (2*grand u) (seed ok).x x t := by
  induction p with
  | start ok' track => exact .base (auxBasis (seed ok').ok track)
  | move _ _ paid ih => exact ih.debit paid (auxBasis paid.after paid.next)
  | @renew D E n c₀ pre _ track ih =>
    exact ih.renew (cycle c₀).1.restart (auxBasis (cycle c₀).2.2.2.2.1 track)

#print axioms auxStart
#print axioms auxChain
end WordSize

