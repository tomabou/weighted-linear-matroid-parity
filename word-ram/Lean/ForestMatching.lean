import ForestProposal
import ForestAdjugate
import ParityInvariantCarry

/-!
The matching is computed over the nonzero rectangle, not guessed or
chosen from the proof. Uniqueness on the tight positive-cut graph
extends to the whole rectangle by the dual inequality. This gives
the same copy schedule for every existential collision continuation.
-/
namespace ForestLine.Executable.Proposal
open Lean.Grind ParityCode ParityRank ParityProjection ParityBridge ParityBud
  ParityNonzero ParityInstall ParityPeelPass ParityPeelMixed ParityBR
  ParityInvariantNext ForestSquare
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {B B' : List Nat}
  (z : ParityCollision.Collision u B B' Q) {m n : Nat → Nat}

variable (d : Proposal F Q)
def matching := recover d.M d.X d.Y

theorem onePair (h : Match z.graph (fun i => i ∈ (z.R++z.U)++(z.Z++z.W)) m) :
    Only z.M (z.R++z.U) (z.Z++z.W) m := by
  have p := ParitySenderClose.prepare (ParityCollision.hit z) z.slots
  have nd := ParityAugment.basic p.labels
  have g := ParitySenderClose.matching (ParityCollision.hit z)
  refine ⟨to_pair nd ((ParityAugment.identify p.exactSupport).mp (ParityTight.forget z.dual h)),?_⟩
  intro n hn i hi
  obtain ⟨_,_,un⟩ := g
  have n' := ParityTight.promote z.dual nd h
    ((ParityAugment.identify p.exactSupport).mpr (as_match nd hn))
  have mem := List.mem_append_left (z.Z++z.W) hi
  exact (un n n' i mem).trans (un m h i mem).symm

theorem exactMatching
    (h : Match z.graph (fun i => i ∈ (z.R++z.U)++(z.Z++z.W)) m) :
    ∀ i ∈ (z.R++z.U)++(z.Z++z.W), (extract z).matching i = m i :=
  recoverEq (ParityAugment.basic (ParitySenderClose.prepare (ParityCollision.hit z) z.slots).labels)
    (onePair z h)

theorem realized :
    Match z.graph (fun i => i ∈ (z.R++z.U)++(z.Z++z.W)) (extract z).matching := by
  obtain ⟨m,h,_⟩ := ParitySenderClose.matching (ParityCollision.hit z)
  have eq := exactMatching z h
  refine ⟨fun i hi => (eq i hi).symm ▸ h.maps i hi,?_,?_,?_,?_⟩
  · intro i hi
    rw [eq i hi,eq _ (h.maps i hi),h.inv i hi]
  · intro i hi; rw [eq i hi]; exact h.non i hi
  · intro i hi; rw [eq i hi]; exact h.edge i hi
  intro c hc i j hi hj
  rw [eq i hi.1] at hi
  rw [eq j hj.1] at hj
  exact h.tight c hc i j hi hj

theorem matchedOnly :
    Only (extract z).M (extract z).X (extract z).Y (extract z).matching :=
  onePair z (realized z)

theorem ready :
    Schedule (extract z).X (extract z).Y (extract z).matching
      ((extract z).tags (extract z).matching) (extract z).newGates := by
  have p := ParitySenderClose.prepare (ParityCollision.hit z) z.slots
  exact ParitySelect.schedule p.labels p.data p.orient (matchedOnly z).1

omit [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem sourceEq {R : List Nat} (eq : ∀ i ∈ R, m i = n i) (p : Gate Nat) :
    ParitySelect.source R m p = ParitySelect.source R n p := by
  have filter : R.find? (fun i => p.mark i && !p.mark (m i)) =
      R.find? (fun i => p.mark i && !p.mark (n i)) := by
    induction R with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.find?_cons,eq x List.mem_cons_self,ih (fun _ h => eq _ (List.mem_cons_of_mem _ h))]
  rw [ParitySelect.source,ParitySelect.source,filter]

omit [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem sameTags (eq : ∀ i ∈ d.X, m i = n i) : d.tags m = d.tags n := by
  simp only [tags,ParitySelect.tags,show ParitySelect.source d.X m = ParitySelect.source d.X n from
    funext (sourceEq eq)]

omit [DecidableEq F] [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem sameInstallation (eq : ∀ i ∈ d.X, m i = n i)
    (sch : Schedule d.X d.Y m (d.tags m) d.newGates) : d.installed m = d.installed n := by
  rw [installed,installed,←d.sameTags eq]
  suffices H : ∀ ps ⊆ d.newGates, ∀ M : Mat F,
      ParityInstall.build (d.tags m) m M ps = ParityInstall.build (d.tags m) n M ps from H _ (fun _ a => a) _
  intro ps
  induction ps with
  | nil => intro _ _; rfl
  | cons p ps ih =>
    intro sub M
    have same : write (d.tags m) m M p = write (d.tags m) n M p := by
      funext i j
      rw [write,write,eq _ (sch.fromRow _ (sub List.mem_cons_self))]
    change ParityInstall.build (d.tags m) m (write (d.tags m) m M p) ps = ParityInstall.build (d.tags m) n (write (d.tags m) n M p) ps
    rw [same]
    exact ih (fun _ h => sub (List.mem_cons_of_mem _ h)) _

theorem exactInstallation
    (h : Match z.graph (fun i => i ∈ (z.R++z.U)++(z.Z++z.W)) m) :
    (extract z).installed (extract z).matching = (extract z).installed m :=
  sameInstallation _ (fun _ h' => exactMatching z h _ (List.mem_append_left _ h')) (ready z)

#print axioms onePair
#print axioms exactMatching
#print axioms realized
#print axioms matchedOnly
#print axioms ready
#print axioms sourceEq
#print axioms sameTags
#print axioms sameInstallation
#print axioms exactInstallation
end ForestLine.Executable.Proposal
