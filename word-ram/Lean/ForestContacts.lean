import ForestExchange

/-! Every exposed position on an old, unvisited gate is a genuine
stored local outlet. The masked pivot, not an assumption on the
exterior table, excludes the hidden normal receiver. -/
namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParityExplore ParitySenderTrack ParitySenderPair
  ParityInvariantPort ParityPeelPass
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {i j l x y : Nat}
  {X Y : List Nat}

theorem coordinates (m : l ∈ k.oldKeys i j) :
    let p := k.gate i j l
    ParityShieldPort.bud p = bud u ∧
    (p.tipRow = true → p.row = tip u) ∧ (p.tipRow = false → p.col = tip u) := by
  rw [gate,dite_eq_left m]
  simp only [Post.oldGate,Post.pairAt,Post.pack,ParityShieldPort.bud,decide_eq_true_eq]
  split <;> simp_all

theorem region (m : l ∈ k.oldKeys i j) (a : x ∈ ParityExplore.axis k.p) :
    ParityPeelPass.inside (k.gate i j l) x ↔ k.q.interior x := by
  obtain ⟨rfl,_,_⟩ := k.oldKey.mp m
  rw [(k.ports (List.mem_append_left _ m)).same,k.q.zoneOld (k.bound a),k.q.inSlot]

theorem storedContact (m : l ∈ k.oldKeys i j)
    (c : Contact k.q.table X Y (k.gate i j l) x) : k.q.node.live x := by
  have inside := (within c).1
  have need (y : Nat) (off : ¬ParityPeelPass.inside (k.gate i j l) y)
      (nz : Touch k.q.table x y) (nt : x ≠ tip u) : k.q.node.live x := by
    have e := (Post.contactIff k.cert.pending.1).mp nz
    obtain ⟨mx,my⟩ := RouteDual.endpoints (p:=k.p) e
    exact (ForestFirstPorts.contactPort k.cert.pending.1 ((k.region m mx).mp inside)
      (fun h => off ((k.region m my).mpr h)) nz).resolve_right (fun a => nt a.2)
  rcases c with ⟨tr,_,r,y,_,out,nz⟩|⟨tc,_,a,y,_,out,nz⟩
  · exact need y out (.inl nz) (fun e => r.2 (e.trans ((k.coordinates m).2.1 tr).symm))
  exact need y out (.inr nz) (fun e => a.2 (e.trans ((k.coordinates m).2.2 tc).symm))

variable (f : meet k.p = some (i,j)) (diff : root k.p.units i ≠ root k.p.units j)
include f diff in
theorem covered (m : l ∈ (k.exchange f diff).old) (e : exposed (k.exchange f diff) l x) :
    k.q.node.live x := k.storedContact (i:=i) (j:=j) m e

#print axioms coordinates
#print axioms region
#print axioms storedContact
#print axioms covered

end ForestLine.Executive.Packet
