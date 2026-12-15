import ParityImmRun
import ParityForkExact
import ParityGrowthFork
import ParityNavigate
import ParityEncounter

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Connect the concrete first collision to the general engine. An immediate double
contact runs the concrete insertion and measured price update before resumption. A terminal cross is closed
with no call to either continuation or to a later search.
-/
namespace ParityResume
open Lean.Grind ParityCode ParityPrice ParityPad ParityCollision ParityBud
  ParityDefect ParityLoop ParityBridge ParityHunt ParityGrowthSolve ParityEncounter
variable {P F S T : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Field F] [DecidableEq F] (u : Input F P) (sc : Scalars P)

inductive Stage (F S : Type) where
  | initial (t : ParityInit.Table Nat F)
  | search (s : S)
  | done (B : List Nat)

structure Driver (F P S T : Type) [IntModule P] [LE P] [Field F] where
  engine : Engine F (Lex P) S T
  resume : ParityInit.Table Nat F → Result P → ImmRun.Move F P → S
  merge : ParityInit.Table Nat F → Result P → S
  rebuild : ParityInit.Table Nat F → Result P → S

variable (b : Driver F P S T)
def read : Stage F S → List Nat
  | .initial t => t.B
  | .search a => b.engine.read a
  | .done B => B

def go (a : S) := (tick u b.engine (scalars sc) a).map (Stage.search (F:=F))

def step : Stage F S → Option (Stage F S)
  | .done _ => none
  | .search a => go u sc b a
  | .initial t =>
    (ParityGrowthSolve.run u sc t).bind fun z =>
      if ParityRaw.base u z.forest z.x = ParityRaw.base u z.forest z.y then
        if ParityGrowthFork.immediate z then
          (ImmRun.perform u sc t z).bind fun y => go u sc b (b.resume t z y)
        else go u sc b (b.merge t z)
      else if defect t.B (lines u) = 2 then some (.done (ParityRaw.basis u z t))
      else some (.search (b.rebuild t z))

def solve := ParityLoop.solve u sc (weight u sc) (half sc)
    Stage.initial (read b) (step u sc b)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def invariant (I : S → Prop) : Stage F S → Prop
  | .initial t => ParityPriceEvent.Valid u sc t
  | .search a => I a
  | .done _ => False

structure Continuation (u : Input F P) (sc : Scalars P) (b : Driver F P S T)
    (I : S → Prop) (J : T → Prop) where
  search : ParityNavigate.Local u sc (drop P) b.engine I J
  resume : ∀ t z (h : Pending u sc t z) (m : ParityGrowthFork.immediate z = true) y,
    ImmRun.perform u sc t z = some y → ImmRun.Checked u sc h m y →
    b.engine.read (b.resume t z y) = t.B ∧ I (b.resume t z y)
  merge : ∀ t z (h : Pending u sc t z), ParityRaw.common u z →
    ParityGrowthFork.immediate z = false →
    let p := ParityGrowthLift.panel u sc h.1 h.2.2.2
    ∀ i j xs ys, ParityGrowthFork.Cut p.units z.x z.y i j xs ys →
    (i = j ∨ (i ≠ j ∧ i/2 = j/2 ∧ ParityGrowth.source t.B (i/2) = true)) →
    (i = j → xs ≠ [] ∧ ys ≠ []) →
    b.engine.read (b.merge t z) = t.B ∧ I (b.merge t z)
  rebuild : ∀ t z, Pending u sc t z → ¬ ParityRaw.common u z →
    0 < defect (ParityRaw.basis u z t) (lines u) →
    ∀ c : Collision u t.B (ParityRaw.basis u z t) (Lex P),
    ParityInvariant.Trace u sc (drop P) c →
    ParitySenderPair.path c.atlas c.x c.y = ParityRaw.route u z →
    ParityInvariantCarry.Follow u sc (drop P) c →
    b.engine.read (b.rebuild t z) = ParityRaw.basis u z t ∧ I (b.rebuild t z)

variable {u sc b} {I : S → Prop} {J : T → Prop}
  (c : Continuation u sc b I J)
include c

theorem carry {s : S} (ok : I s) (base : Basis (matrix u) u.rows (b.engine.read s))
    (nz : 0 < defect (b.engine.read s) (lines u)) :
    ∃ a, go u sc b s = some a ∧
      ∃ z : Collision u (b.engine.read s) (read b a) (Lex P),
        (defect (b.engine.read s) (lines u) = 2 → Last u sc (drop P) z) ∧
        (After z → (Guarded z → Carried z) → 0 < defect (read b a) (lines u) →
          invariant u sc I a) := by
  obtain ⟨a,r,z,l,h⟩ := (ParityNavigate.controller (scalars sc) c.search).advance s ok base nz
  exact ⟨.search a,by rw [go,r]; rfl,z,l,h⟩

theorem controller : Controller u sc (drop P) (read b) (step u sc b) (invariant u sc I) := by
  constructor
  intro a hi base nz
  cases a with
  | done B => exact False.elim hi
  | search s => exact carry c hi base nz
  | initial t =>
    have v : ParityPriceEvent.Valid u sc t := hi
    change 0 < defect t.B (lines u) at nz
    obtain ⟨z,r,w⟩ := complete u sc c.search.even nz v
    have pre : Pending u sc t z := ⟨v,nz,r,w⟩
    rw [step,r,Option.bind_some]
    simp only [read]
    split
    next same =>
      split
      next now =>
        obtain ⟨y,f,h⟩ := ImmRun.complete u sc c.search.even pre now
        rw [f,Option.bind_some]
        obtain ⟨eq,inv⟩ := c.resume t z pre now y f h
        have a := carry c inv (by rw [eq]; exact base) (by rw [eq]; exact nz)
        rw [eq] at a
        exact a
      next other =>
        have no : ParityGrowthFork.immediate z = false := Bool.eq_false_iff.mpr other
        obtain ⟨i,j,xs,ys,cut,_,cases⟩ := ParityGrowthFork.shape u sc v w same
        obtain ⟨eq,h⟩ := c.merge t z pre same no i j xs ys cut cases
          (fun e => ParityForkExact.proper u sc c.search.even nz v w r cut e no)
        have a := carry c h (by rw [eq]; exact base) (by rw [eq]; exact nz)
        rw [eq] at a
        exact a
    next diff =>
      obtain ⟨col,tr,path⟩ := witness u sc v w diff
      have dec := (update col v.basis).2.2
      split
      next last =>
        refine ⟨_,rfl,?_⟩
        exact ParityInvariantCarry.advance tr v.basis (fun _ pos => False.elim (by omega))
      next more =>
        have pos : 0 < defect (ParityRaw.basis u z t) (lines u) := by omega
        obtain ⟨follow⟩ := ParityInvariantCarry.next tr v.basis
        obtain ⟨eq,inv⟩ := c.rebuild t z pre diff pos col tr path follow
        refine ⟨_,rfl,?_⟩
        have good := ParityInvariantCarry.advance tr v.basis (fun _ _ => inv)
        rw [←eq] at good
        exact good

theorem correct : Solves u (solve u sc b) :=
  ParityPrice.correct u sc Stage.initial (read b) (step u sc b) (invariant u sc I)
    (fun _ v => ⟨rfl,fun _ => v⟩) (controller c)

#print axioms carry
#print axioms controller
#print axioms correct
end ParityResume
