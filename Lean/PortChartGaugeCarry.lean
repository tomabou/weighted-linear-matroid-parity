import PortChartGaugeInheritance

/-! A deterministic all-key ledger for the actual sweep. Existing words survive even structurally disruptive visits. Only a newly issued normal cut appends an entry. -/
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

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Stack
open ForestLine.Executable (Frontline)
open Sweeper (Pass Clear)
variable {xs : List Nat}

open Sweeper (record solve carry Hook)

def held (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (routes : Heritage.MapBook) := Corresponds u s.desk ∧ Holds sc u s w routes

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def update (s : Frontline F P) (w : Books P) (routes : Heritage.MapBook) :=
  match s.desk.meet with
  | none => routes
  | some (i,j) => extend s.desk w (s.desk.indexedFork i j) routes

def trace (sc : Scalars P) (s : Frontline F P) (w : Books P) (routes : Heritage.MapBook) :=
  record update sc (3*s.width) s w routes

theorem traced (base : OpenPhase sc u s w) (cab : Cabinet s w)
    (corr : Corresponds u s.desk) (p : Holds sc u s w routes)
    (cl : Clear s) (step : s.next=some z) : Holds sc u z (w.next s) (update s w routes) := by
  have v := base.base.armed.ready.live
  unfold Frontline.next at step
  unfold Books.next update
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst z
      exact p
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst z
      let c := s.desk.indexedFork i j
      let t := s.desk.vacant
      let how := s.desk.route s.mark c
      have resp : how=.fuse := (cl.structural base m eq).1
      change ∀k∈(w.respond s.desk c t (t+1) how).cs,
        Settled sc u (how.apply s.desk c t (t+1)).shelf
          (w.respond s.desk c t (t+1) how) (extend s.desk w c routes) k
      rw [resp]
      exact fold base (v.forkRead m eq) (s.desk.fresh c) cab corr m p
    simp [eq] at step

theorem swept (p : Holds sc u s w routes) (trail : Pass sc u w s xs z) :
    Holds sc u z w routes := by
  have B := trail.structural.2.2.2.2.1
  intro k mk
  exact ⟨B.symm ▸ (p k mk).1,fun _ m e=>(p k mk).2 _ m (exposedPass trail mk m e)⟩

theorem hook (sc : Scalars P) (u : Input F P) : Hook sc u update (held sc u) :=
  ⟨fun base cab _ p _ _ _=>⟨p.1.clock _,clock base cab p.2 _⟩,
   fun base cab _ p cl step=>⟨p.1.step base cl step,traced base cab p.1 p.2 cl step⟩,
   fun _ _ _ p trail=>⟨p.1.pass trail,swept p.2 trail⟩⟩

theorem carried (base : OpenPhase sc u s w) (cl : Clear s) (cab : Cabinet s w)
    (paid : w.paidAll) (corr : Corresponds u s.desk) (p : Holds sc u s w routes) :
    let z := solve sc s w
    Corresponds u z.1.desk ∧
      ∀k∈z.2.cs,Settled sc u z.1.desk.shelf z.2 (trace sc s w routes) k :=
  carry (x:=routes) (hook sc u) base cl cab paid ⟨corr,p⟩

#print axioms traced
#print axioms swept
#print axioms hook
#print axioms carried
end Stack
end Gauge
end Reopen
end Exit
end PortChart

