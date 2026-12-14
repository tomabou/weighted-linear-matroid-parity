import PortChartGaugeBirth

/-! Previously issued words are not recomputed. Their original digit region, base price and every active-axis price are preserved; the contact subset follows from the actual exterior shadow argument. -/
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
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable (base : OpenPhase sc u s w)
    (fork : Fork base.base.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r)

include base fork fr

theorem still (cab : Cabinet s w) (mk : k∈w.cs) :
    start (w.folder s.desk c t b) k=start w k := by
  have m : k∈(w.folder s.desk c t b).cs := by
    dsimp only [Books.folder]
    cases s.desk.s.before c
    · exact mk
    exact List.mem_cons_of_mem _ mk
  have old := docket base cab
  have new := newDocket base fork fr cab
  obtain ⟨sets,link⟩ := folderOld (a:=s.desk) (c:=c) (t:=t) (b:=b) mk
  have same : tip (w.folder s.desk c t b) k=tip w k := by
    simp only [tip,sets,link]
  rw [←new.fromTip m,←old.fromTip mk,same]
  exact oldHeight w fr (base.base.escrow.loc.scope _ mk _ (old.both mk).1)

theorem inherited (cab : Cabinet s w) (mk : k∈w.cs)
    (old : Settled sc u s.desk.shelf w routes k) :
    Settled sc u (s.desk.clip c t b).shelf (w.folder s.desk c t b)
      (extend s.desk w c routes) k := by
  have same : (s.desk.clip c t b).shelf.B=s.desk.shelf.B :=
    (ForestLine.Executable.Shelf.basis (s:=s.desk.shelf) (d:=s.desk.tag c t b)).1
  have sets := (folderOld (a:=s.desk) (c:=c) (t:=t) (b:=b) mk).1
  have inside : place (w.folder s.desk c t b) k=place w k := by
    funext j
    simp only [place,sets]
  obtain ⟨n,live,normal,price⟩ := old.1.node
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [retained mk,sets]
    exact old.1.inner
  · rw [retained mk]
    exact old.1.occupied
  · rw [inside,same,retained mk]
    refine ⟨n,live,normal,?_⟩
    intro i active
    have inn := old.1.inner _ ((live i).mp active)
    have axis := base.base.escrow.loc.scope _ mk _ inn
    rw [still base fork fr cab mk,oldHeight w fr axis]
    exact price i active
  intro i active ex
  rw [sets] at active
  rw [retained mk]
  exact old.2 _ active (exposedFold base fork fr mk active ex)

theorem fold (cab : Cabinet s w) (corr : Corresponds u s.desk) (hit : s.desk.meet=some (x,y))
    (p : Holds sc u s w routes) :
    ∀k∈(w.folder s.desk c t b).cs, Settled sc u (s.desk.clip c t b).shelf
      (w.folder s.desk c t b) (extend s.desk w c routes) k := by
  have v := base.base.armed.ready.live
  obtain ⟨r,st⟩ := base.base.plain.normal v fork (v.found hit).2.2
  intro k m
  have eq : (w.folder s.desk c t b).cs=Desk.spare w.cs::w.cs := by
    simp only [Books.folder,st,Books.attach]
  rw [eq] at m
  rcases List.mem_cons.mp m with e|old
  · subst k
    exact born base fork fr st corr hit
  exact inherited base fork fr cab old (p _ old)

#print axioms still
#print axioms inherited
#print axioms fold
end Stack
end Gauge
end Reopen
end Exit
end PortChart

