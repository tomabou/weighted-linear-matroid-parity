import WordPricePath
import WordPricePrimary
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

open ParityBud PortController SinglePortStart PortChart PortEvent PortPivot ParityMachine ParityRectRun
open ParityPriceDigits (count)
variable {y : Ctrl F P} {D : Job F P} {T : TensorBlocks.Table} {program : Cmd}


structure Seed (π : Axis (Lex P)) (S : Nat) (D : Job F P) : Prop where
  pair : ∀ j<grand D.u,π.Small S (pairPrice D.x j)
  launch : ∀ r<D.u.m,π.Whole S (pairPrice D.x (count D.u+r))

theorem Seed.stamp (a : Seed π S D) : π.Small (3*S) (PortLaunch.stamp D) := by
  have p := a.pair D.d.line (by have := D.offer.line;unfold grand;omega)
  have q := (Axis.Whole.twice p).sub (a.launch _ D.offer.row)
  have b := q.sub (a.launch _ D.offer.col)
  have eq := clock_eq D.sc D.u D.x D.d
  unfold gap at eq
  apply Axis.Whole.exact
  rw [PortLaunch.stamp,eq,
      show pairPrice D.x D.d.line - pairPrice D.x (count D.u+D.d.top) +
        (pairPrice D.x D.d.line - pairPrice D.x (count D.u+D.d.mate)) =
        pairPrice D.x D.d.line + pairPrice D.x D.d.line -
        pairPrice D.x (count D.u+D.d.top) - pairPrice D.x (count D.u+D.d.mate) by grind only,
      show 3*S=S+S+S by omega]
  exact b

theorem Seed.price (a : Seed π S D) (m : i<span D.u) :
    π.Small (6*S) (PortPivot.resumeH D.u D.sc D.x D.d i) := by
  have g := a.pair (i/2) (by have := totalColumns D.u D.even;omega)
  suffices v : π.Small (6*S) (atPrice D.u D.x (PortLaunch.stamp D) i) by
    unfold resumeH
    split
    · exact v.neg
    exact v
  unfold atPrice
  dsimp only
  split
  next live =>
    have ok : PortPivot.gate D.u (i/2) < D.u.m := by
      have h := last_spec (Live D.u (i/2)) D.u.m
      unfold PortPivot.gate PortPivot.sender
      cases e : PortPivot.last (Live D.u (i/2)) D.u.m with
      | none => exact D.legal.1
      | some r => rw [e] at h;exact h.1
    have cost := a.pair (count D.u + PortPivot.gate D.u (i/2)) (by unfold grand;omega)
    have b : π.Small (5*S) (PortPivot.shift D.u D.x (PortLaunch.stamp D) (i/2)) := by
      unfold PortPivot.shift
      split
      · exact (a.stamp.sub (g.sub cost)).mono (by omega)
      exact π.empty _ 
    split
    · exact (g.add b).mono (by omega)
    exact (g.sub b).mono (by omega)
  split
  · exact (g.add a.stamp).mono (by omega)
  exact (g.sub a.stamp).mono (by omega)

theorem Seed.start (a : Seed π S D) (ok : PortWeighted.Started T program D y) (n : Nat) :
    Bounds π S n (9*S) (6*S) (PortLaunch.frontline D.u D.sc T y) (initial D.u y) := by
  have read (i) (m : i∈(PortLaunch.desk D.u D.sc T y).shelf.axes) :
      π.Small (6*S) (PortLaunch.read D.u y i) := by
    have on := List.mem_range.mp ((PortLaunch.launchedAxes ok).2.mem_iff.mpr m)
    rw [PortLaunch.readExact ok.fresh.signed on]
    exact a.price on
  have origin : π.Small (3*S) (PortLaunch.desk D.u D.sc T y).s.origin := by
    change π.Small _ (-PortLaunch.signedTime D.u D.sc y)
    rw [PortLaunch.exactTime ok.fresh.signed]
    exact a.stamp.neg
  refine ⟨by omega,?_,origin.mono (by omega),read⟩
  intro i m
  have p := read i m
  cases grade (PortLaunch.frontline D.u D.sc T y).desk (PortLaunch.frontline D.u D.sc T y).mark i
  · exact (p.sub origin).mono (by omega)
  · exact p.mono (by omega)
  exact (p.add origin).mono (by omega)

#print axioms Seed.start
end WordSize
