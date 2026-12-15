import ForestSelect

/-!
Only finite computations on the underlying arrays are used in the new
state readouts below. The theorem relates these executable readouts
pointwise to the masked pivot, price ledger and reachable scan state.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParitySenderTrack ParityGrowthLift ParityGrowthFork ParityPricePlain
variable {F P : Type} {u : Input F P}

namespace Choice
variable (c : Choice)

def uses (k : Nat) : Bool :=
  decide (k ∈ idsOf c.xs ∨ k ∈ idsOf c.ys ∨ (c.i ≠ c.j ∧ k = c.i/2))
def inside (x : Nat) := c.uses (x/2)
def gate (z : Result P) := if c.i = c.j then some (mouth z c.xs) else none
def parent := if c.i = c.j then some c.i else none

def zone (u : Input F P) : Option Nat → Nat → Bool
  | none => (fun x => c.inside x || (c.parent.isSome && decide (x = tip u)))
  | some k => ParityPriceMotion.S k

def initial (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) (x : Nat) :=
  (c.inside x && decide (c.gate z ≠ some x)) ||
  decide ((frame u t.B z.h z.forest).role x = .plus)

def roster (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  (List.range (2*(u.g+u.m/2))).filter (c.initial u t z)

variable [Field F] [DecidableEq F]

def table (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  match c.parent,c.gate z with
  | some r,some g =>
    if r ∈ t.B then
      ParityInsert.create false c.inside c.inside t.M r g (tip u) (bud u)
    else
      ParityInsert.create true c.inside c.inside t.M r g (bud u) (tip u)
  | _,_ => t.M

variable [IntModule P] [DecidableEq P]

def reduced (u : Input F P) (z : Result P) (x : Nat) :=
  match c.parent with
  | none => z.h x
  | some r => if x = tip u then z.h r else if x = bud u then -z.h r else z.h x

def signed (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) (x : Nat) :=
  c.reduced u z x + burden u t z x

def result (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  sweep (c.table u t z) t.B z.h (Post.idle u t z).length (c.roster u t z) (Post.idle u t z)
end Choice

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {c : Choice}

structure Readout (c : Choice) (q : Post w) : Prop where
  chosen : Matches c q
  mask : c.inside = ForestLine.mask q.lines
  zone : c.zone u = q.zone
  parent : c.parent = q.parent.map axis
  gate : c.gate z = q.gate
  table : c.table u t z = q.table
  reduced : c.reduced u z = q.reduced
  signed : c.signed u t z = q.signed
  roster : c.roster u t z = q.roster
  result : c.result u t z = q.result

theorem readout (h : Matches c q) : Readout c q := by
  unfold Matches at h
  have parent : c.parent = q.parent.map axis := h.parent.symm
  have gate : c.gate z = q.gate := h.gate.symm
  have mask : c.inside = ForestLine.mask q.lines := by
    funext x
    simp [Choice.inside,Choice.uses,ForestLine.mask,h.lines,consumed]
  have table : c.table u t z = q.table := by
    rw [Choice.table,mask,gate,parent,Post.table]
    cases q.parent <;> cases q.gate <;> rfl
  have reduced : c.reduced u z = q.reduced := by
    funext x
    rw [Choice.reduced,parent,Post.reduced]
    cases q.parent <;> rfl
  have roster : c.roster u t z = q.roster := by
    rw [Choice.roster,Post.roster]
    congr 1
    funext x
    classical
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [Choice.initial,mask,gate,ForestLine.mask,Post.initial,q.exactLive]
  refine ⟨h,mask,?_,parent,gate,table,reduced,?_,roster,?_⟩
  · funext k
    cases k with
    | none => rw [Choice.zone,Post.zone,parent,mask,Option.isSome_map]
    | some k => rfl
  · funext x
    rw [Choice.signed,reduced,Post.signed]
  rw [Choice.result,table,roster,Post.result]

theorem computes (run : ParityEncounter.run u sc = .merge t z) :
    ∃ w : Certificate u sc t z, ∃ q : Post w, Readout (select u z) q ∧ q.Physical := by
  have h := ParityEncounter.progress u sc
  rw [run] at h
  obtain ⟨q,c⟩ := selected h.1.1 h.1.2.2.2 h.2
  exact ⟨_,q,readout c,q.physical h.1.1 c.ready⟩

#print axioms readout
#print axioms computes

end ForestLine.Executable
