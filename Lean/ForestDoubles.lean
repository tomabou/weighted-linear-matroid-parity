import ForestDynamic

/-!
At one price there is at most one terminal obstruction to growth:
either a collision of senders, or a pair of hits on opposite ends
of an idle line, up to reversal. The latter case includes x = y.
Virtual attachment is justified by the same chronological rules as
an actual attachment, so no hypothetical future price or tie policy
is assumed.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestTransport ForestLine.Executable
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g a b : Nat}

  {c : Choice} {s : Pulse P}


variable {g' : Nat}

structure Twin (q : Post w) (s : Pulse P) (x g y : Nat) : Prop where
  idle : g/2 ∈ s.L
  left : q.Hit s x g
  right : q.Hit s y (mate g)

theorem inverseMate (g : Nat) : mate (mate g) = g := by
  have a := partner g
  have b := partner (mate g)
  omega

theorem Twin.flip (hit : q.Twin s x g y) : q.Twin s y (mate g) x :=
  ⟨(partner g).1.symm ▸ hit.idle,hit.right,by rw [inverseMate]; exact hit.left⟩

theorem Hit.carries (hit : q.Hit s x y) (after : y ∈ s.R) (g : Nat) :
    q.Hit (Executable.attach s g) x y :=
  ⟨hit.different,List.mem_cons_of_mem _ hit.live,.inl (List.mem_cons_of_mem _ after),
    hit.height,hit.tight⟩

theorem Twin.emerges (hit : q.Twin s x g y) :
    q.Hit (Executable.attach s g) y (mate g) :=
  ⟨hit.right.different,List.mem_cons_of_mem _ hit.right.live,.inl List.mem_cons_self,
    hit.right.height,hit.right.tight⟩

theorem Twin.carries (hit : q.Twin s x g y) (nd : s.L.Nodup) (ne : g/2 ≠ g'/2) :
    q.Twin (Executable.attach s g') x g y := by
  have id : g/2 ∈ (Executable.attach s g').L := nd.mem_erase_iff.mpr ⟨ne,hit.idle⟩
  exact ⟨id,⟨hit.left.different,List.mem_cons_of_mem _ hit.left.live,.inr id,
    hit.left.height,hit.left.tight⟩,⟨hit.right.different,List.mem_cons_of_mem _ hit.right.live,
     .inr ((partner g).1.symm ▸ id),hit.right.height,hit.right.tight⟩⟩

#print axioms inverseMate
#print axioms Twin.flip
#print axioms Hit.carries
#print axioms Twin.emerges
#print axioms Twin.carries
namespace Chronicle
variable (ch : q.Chronicle c s)
include ch

theorem arrived (hit : q.Twin s x g y) : q.Chronicle c (Executable.attach s g) :=
  .attach ch hit.left hit.idle

theorem noAcross (l : q.Hit s x y) (right : y ∈ s.R) (r : q.Twin s a g b) : False := by
  have prior (i : Nat) (hi : i ∈ s.R) : i ≠ mate g := by
    intro eq
    subst i
    exact (ch.market.pattern.axes _ hi).2 (by rw [(partner g).1]; exact r.idle)
  have after := ch.arrived r
  rcases after.singlePair (l.carries right g) (List.mem_cons_of_mem _ right)
      r.emerges List.mem_cons_self with ⟨_,e⟩|⟨e,_⟩
  · exact prior y right e
  exact prior x l.live e

theorem twinLine (l : q.Twin s x g y) (r : q.Twin s a g' b) : g/2 = g'/2 := by
  apply Classical.byContradiction
  intro ne
  exact (ch.arrived l).noAcross l.emerges List.mem_cons_self
    (r.carries ch.market.pattern.nodup (Ne.symm ne))

theorem twinUnique (l : q.Twin s x g y) (r : q.Twin s a g' b) :
    (g = g' ∧ x = a ∧ y = b) ∨ (g = mate g' ∧ x = b ∧ y = a) := by
  have same := ch.twinLine l r
  have dis := partner g'
  have e : g = g' ∨ g = mate g' := by omega
  rcases e with e|e
  · subst g
    exact .inl ⟨rfl,ch.singleGate l.left r.left,ch.singleGate l.right r.right⟩
  subst g
  exact .inr ⟨rfl,ch.singleGate l.left r.flip.left,ch.singleGate l.right r.flip.right⟩

#print axioms arrived
#print axioms noAcross
#print axioms twinLine
#print axioms twinUnique
end Chronicle
end ForestLine.Post
