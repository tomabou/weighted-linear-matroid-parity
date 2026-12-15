import WordFieldRosterPatch
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open BoardCalendar BoardWalk
variable {s₀ s₁ : Frontline F P} {z₀ : Log F P} {q₀ : Tiles} {pool : Nat→Roster}
    {δ : Lex P} {trail : Legs} {mark : Nat→Option Nat}

def bases (A : Desk F P) := (A.shelf.B,A.shelf.N)

theorem clip (A : Desk F P) (c : Cutout) (t d : Nat) : bases (A.clip c t d)=bases A :=
  Prod.ext (A.shelf.basis (A.tag c t d)).1 (A.shelf.basis (A.tag c t d)).2

theorem latch (s : Frontline F P) (i j t d : Nat) : bases (s.fuseAt i j t d).desk=bases s.desk := by
  unfold Frontline.fuseAt
  dsimp only
  cases s.desk.route s.mark (s.desk.indexedFork i j) with
  | fuse=>exact clip _ _ _ _
  | swing | scrub=>rfl

theorem sweep (tr : Sweeper.Pass sc u w s₀ xs s₁) : bases s₁.desk=bases s₀.desk := by
  induction tr with
  | stop=>rfl
  | more v _ ih=>rw [ih];cases v <;>rfl

theorem cascade (q : Tiles) (pool : Nat→Roster) (z : Log F P) (r : Nat) (xs : Legs) :
    bases (Log.cascade q pool z r xs).desk=bases z.desk:=by
  induction xs generalizing z r with
  | nil=>rfl
  | cons ij _ ih=>cases ij;rw [Log.cascade,ih];rfl

theorem openDoor (z : Log F P) (V : RebuildLive.State F (Lex P)) (k : Nat) (mk : k∈V.w.keys)
    (q : Tiles) (pool : Nat→Roster) (r p : Nat) (xs : Legs) (cells : Nat→Roster) :
    bases (((z.settle V δ).openNow V k mk q pool r p xs).shade cells).desk=bases z.desk:=by
  change bases ((z.settle V δ).openNow V k mk q pool r p xs).desk=bases z.desk
  unfold Log.openNow
  dsimp only
  rw [cascade]
  rfl

theorem putDoor (z : Log F P) (mark : Nat→Option Nat) (pool : Nat→Roster) (w : Books P)
    (kids : List Nat) (xs : Legs) (r p t d : Nat) (routes : Nat→List Nat) :
    bases (Pocket.put z mark pool w kids xs r p t d routes).result.front.desk=bases z.desk:=by
  unfold Pocket.put Settlement.done
  dsimp only
  split
  · exact clip z.desk _ _ _
  rfl

theorem pages (h : Station sc u s₀ w) (l : Log F P) (k : Nat) (mk : k∈w.cs)
    (δ : Lex P) (L : List Nat) (routes : Nat→List Nat) (mate : Nat→Nat) (t d : Nat) :
    bases (h.withPages l k mk δ L routes mate t d).result.front.desk=bases l.desk:=by
  unfold Station.withPages
  dsimp only
  rw [putDoor]
  exact openDoor (δ:=δ) l (h.shiftBoard δ) k mk _ _ _ _ _ _

theorem stable (step : Debit a D y E bill) : bases y.line.desk=bases x.line.desk:=by
  cases step.event with
  | edit sel _ =>
    unfold Frontline.next at sel
    split at sel
    next i j hit =>
      split at sel
      next same=>cases Option.some.inj sel;exact latch x.line i j _ _
      contradiction
    next =>
      split at sel
      next i j _=>cases Option.some.inj sel;rfl
      contradiction
  | join hit same _ _=>exact latch x.line _ _ _ _
  | rise _ _=>rfl
  | pulse _ tr _ _ =>
    have eq:=sweep tr
    exact eq
  | @release δ l q t d k _ _ tr _ same _ _ _ old _ =>
    have take:=old.cash
    simp only [Station.pull,old.selected,dite_eq_left old.mature.1,Option.some.injEq] at take
    change bases q.result.front.desk=_
    rw [←take,pages,same]
    exact sweep tr

#print axioms stable
end Roster.Journal
end Salary
end WordRAM.Native.Low32
