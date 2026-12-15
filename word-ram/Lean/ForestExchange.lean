import ForestSlots
import ForestCommute
import ParityNavigate

/-!
Instantiate a genuine second exchange on the same dual prices, table,
inverse and sender path as the physical capture. No input partition of
dummy pairs or list of slot witnesses is required.
-/
namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParityExplore ParitySenderTrack ParitySenderPair
  ParityBare ParityCollision ParityBridge RoutePlan

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {i j : Nat}

theorem extended : Extended k k.q.zones ((select u k.raw.z).ownerExt u) :=
  ⟨k.agree,k.old,k.conf⟩

variable (f : meet k.p = some (i,j)) (diff : root k.p.units i ≠ root k.p.units j)

noncomputable def exchange :
    Collision u k.p.B (swap k.p.B k.p.N (path k.p.atlas i j)) (Lex P) := by
  let L := path k.p.atlas i j
  have h := ParitySenderScan.found _ _ (dis k.valid) f
  refine ⟨k.p.N,swap k.p.N k.p.B L,d k.p L,e k.p L,r k.p L,c k.p L,stay k.p.B L,
    take k.p.B L,take k.p.N L,k.oldKeys i j,k.newKeys i j,k.gate i j,
    k.p.M,k.p.K,k.extended.g,k.extended.units,RouteDual.graph k.p k.q.zones,k.extended.atlas,
    RouteDual.dual k.agree (rows k.p L) (cols k.p L),k.slots f diff,
    i,j,k.p.pts,(k.extended.found _ _).trans f,?_,
    k.extended.locality,k.extended.marks,k.extended.real,?_,
    k.valid.part.subset,RoutePlan.represents k.valid L⟩
  · rw [k.extended.rootEq h.1.2.1,k.extended.rootEq h.1.2.2]
    exact diff
  · rw [k.extended.pathEq h.1.2.1 h.1.2.2]
    exact partition k.valid f diff

include f diff

theorem linked : ParityNavigate.Linked k.p i j (k.exchange f diff) := by
  have h := ParitySenderScan.found _ _ (dis k.valid) f
  exact ⟨rfl,rfl,k.extended.pathEq h.1.2.1 h.1.2.2,rfl,(rows _ _).symm,
    (cols _ _).symm,rfl,rfl,rfl,rfl,rfl,k.agree⟩

theorem receipt :
    let z := k.exchange f diff
    ParityInvariantPrice.Ledger u sc (drop P) k.p.B z.N z.M z.dual.h :=
  k.col.chronicle.market.ledger

#print axioms extended
#print axioms linked
#print axioms receipt

end ForestLine.Executive.Packet
