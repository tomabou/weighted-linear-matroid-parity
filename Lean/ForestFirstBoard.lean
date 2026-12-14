import ForestAdmission

/-! Convert the first, uncontracted crossing to the same raw board
representation used by later crossings. All axes, replacement keys
and off-axis predicates are functions of the first ticket alone. -/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBridge ParityPad
  ParityDefect ParityCollision ParityLoop ParityInvariant ParityPriceMotion
  ParitySenderTrack ParitySenderPair ParityBud
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]
  [DecidableEq P]

def firstBoard (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :
    Proposal F (Lex P) :=
  let L := ParityRaw.route u z
  let new := (cuts u t).filter (fun i =>
    decide (¬ z.time ≤ 0 ∧ pop (ParityGrowthWide.S u i) L ≠ 0))
  ⟨t.B,t.N,ParityRaw.basis u z t,ParityBare.swap t.N t.B L,
    [],[],[],[],ParityBare.stay t.B L,ParityBare.take t.B L,ParityBare.take t.N L,
    [],new,ParityBare.door (ParityPriceDigits.count u),t.M,fun _ _ => 0,
    ParityGrowthWide.S u,cuts u t,ParityGrowthLift.matrixPrice u t z,fun _ => z.time⟩

variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {t : ParityInit.Table Nat F} {z : Result P}

theorem firstAdmission (h : ParityEncounter.Pending u sc t z) (diff : ¬ParityRaw.common u z) :
    Proposal.Admitted u sc (firstBoard u t z) := by
  let p := ParityGrowthLift.panel u sc h.1 h.2.2.2
  have v := ParityGrowthLift.valid u sc h.1 h.2.2.2
  have m := ParityGrowthLift.meet u sc h.1 h.2.2.2
  have sub := ParityGrowthLift.path_in u sc h.1 h.2.2.2
  have plain := ParityGrowthLift.plain u sc h.1 h.2.2.2
  have prior := ParityGrowthLift.ledger u sc h.1 h.2.2.2
  have a := ParityEncounter.arrays u sc h.1 h.2.2.2
  have other : root p.units z.x ≠ root p.units z.y := by
    rw [ParityRaw.rooted a,ParityRaw.rooted a]
    exact diff
  have eq : path p.atlas z.x z.y = ParityRaw.route u z := ParityRaw.exact_route a
  apply Proposal.admitBoard _ h.1.basis (ParityBare.history plain v m other sub prior)
  simp only [firstBoard,ParityRaw.basis,←eq]
  rfl

#print axioms firstAdmission

end ForestLine.Executable
