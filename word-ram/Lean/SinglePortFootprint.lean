import SinglePortReady
import RebuildGeometry
/-!
# The simultaneous real output satisfies local (not just global) equality
All parity, slot and pricing assertions refer to the same v0.3 output labels.
-/
namespace SinglePortFootprint
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision
  ParityInvariantRequest ParityPeelPass ParityInvariantWitness ParitySource
  ParityInvariantPost ParityInvariantPrice ParityInvariantCuts ParityUnperturb
  ParityInvariantCarry ParityProgressShape ParityDefect ParityConnectGate
  SinglePortOldSlots SinglePortLines SinglePortInterior SinglePortReady
  RebuildGeometry
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat} {J : Nat} {L X Y : List Nat}
  {v : Endpt (Line z J)} {M : Nat → Nat → F} {h : Nat → Q}

def pairAt (z : Collision u B B' Q) (k : Nat) :=
  ((active z k).row,(active z k).col)

theorem allGates (z : Collision u B B' Q) :
    (keys z).map (active z) = gates z := by
  have keep : z.old.map (active z) = z.old.map z.gate := by
    apply List.map_congr_left
    intro k hk
    unfold active ParityConnectSlots.prepare
    rw [ite_eq_left (z.slots.missed k hk)]
  rw [keys,List.map_append,keep]
  rfl

theorem gatePerm (z : Collision u B B' Q) :
    ((z.D++T z)++(z.E++C' z)).Perm (ends ((keys z).map (pairAt z))) := by
  have eq : ParityGateSum.wires (gates z) = (keys z).map (pairAt z) := by
    rw [←allGates,ParityGateSum.wires,List.map_map]; rfl
  rw [←eq]
  have s := ParityConnectSlots.endsNames (gates z)
  simp only [ParityConnectSlots.names,gates,List.map_append,z.slots.rows,z.slots.cols] at s
  exact s

theorem arranged (part : (ends (lines u)).Perm (B++z.N)) :
    ((rows z)++(cols z)).Perm (ends (lines u)++ends ((keys z).map (pairAt z))) :=
  (ParityLayout.grouping _ _ _ _).trans
    ((z.slots.labels.live.trans part.symm).append (gatePerm z))

theorem separated (z : Collision u B B' Q) : ((rows z)++(cols z)).Nodup := by
  have n := ParityConnectLabels.allAfter (layout z)
  simp only [List.nodup_append,List.mem_append] at n
  simp only [rows,cols,List.nodup_append,List.mem_append]
  grind

def world (z : Collision u B B' Q) (part : (ends (lines u)).Perm (B++z.N))
    (cuts : Shape z) : World where
  G := lines u
  S := z.dual.S
  keys := keys z
  t := pairAt z
  unique := ParityInvariantCuts.unique z
  labels := (arranged part).nodup_iff.mp (separated z)
  real := fun _ hk _ he => ParityInvariantCuts.whole (cuts.cut _ (stored z hk)) he
  own := fun _ hk _ hj => splitKey (indexed z hj).2 (stored z hk)

theorem footprint (part : (ends (lines u)).Perm (B++z.N)) (cuts : Shape z)
    (hj : J ∈ z.new) (w : Ready z M h J v X Y) :
    Footprint (world z part cuts) J (orig v) (X++Y) := by
  refine ⟨List.mem_append_right _ hj,part.mem_iff.mpr (real v),
    List.nodup_cons.mpr ⟨w.omitEnd,w.regular.nd⟩,?_,?_,w.fullPairs,?_⟩
  · intro i hi
    exact (arranged part).mem_iff.mp
      (List.mem_append.mpr ((List.mem_append.mp hi).imp (fun t => w.row t) (fun t => w.col t)))
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|inside
    · exact internal cuts hj v
    exact (w.live i inside).1
  intro k hk i hi
  obtain ⟨m,_⟩ := indexed z hk
  obtain ⟨r,c⟩ := w.slots _ m
  constructor
  · exact fun t => (w.live _ t).1
  intro inH
  rcases hi with rfl|rfl
  · exact List.mem_append_left _ (r.mpr inH)
  exact List.mem_append_right _ (c.mpr inH)

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

omit [OrderedAdd Q] in
theorem coveredBelow (cuts : Shape z) (n : Normal z J)
    (k : Nat) (hk : k ∈ z.dual.cs) (nz : z.dual.q k ≠ 0)
    (low : Below z.dual.S k J) : k ∈ keys z := by
  have b := z.dual.nonneg k hk
  have pos : 0 < z.dual.q k := by grind
  rcases cuts.active _ hk pos with old|dummy|src
  · exact List.mem_append_left _ old
  · obtain ⟨i,m,s⟩ := dummy
    apply List.mem_append_right
    refine (z.slots.select k).mpr ⟨hk,pos,?_⟩
    intro zero
    exact (ParityTight.zero _).mp zero i (by simp only [List.mem_append] at m ⊢; grind) s
  obtain ⟨e,m,one,inside⟩ := src
  have both := n e m (low _ inside)
  exact False.elim (Bool.false_ne_true (both.symm.trans one))

omit [OrderedAdd Q] in
theorem localBalance (part : (ends (lines u)).Perm (B++z.N)) (cuts : Shape z)
    (hj : J ∈ z.new) (n : Normal z J) (w : Ready z M h J v X Y) :
    gap z.dual.S (localKeys (world z part cuts) z.dual.cs J)
      (post z h) z.dual.q (X++Y) = 0 := by
  have p := footprint part cuts hj w
  refine (gapLocal p (post z h) (fun k hk =>
    z.slots.lam _ hk _ ((z.slots.select _).mp hj).1) ?_).trans w.balanced
  exact fun k hk nz _ lo => coveredBelow cuts n _ hk nz lo

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {π : Forget Q P}

/-- A simultaneous repair result in the original collision interface.
Every premise refers to a pre-exchange object or the successful search.
'Signed gap = 0' is proved both globally and after charging only strict
descendants, and Footprint supplies all the combinatorial inputs to the
next local dual move. -/
theorem initialized (tr : ParityInvariant.Trace u sc π z)
    (base : Basis (ParityPad.matrix u) u.rows B) (a : Prior z g)
    (sourceFree : ∀ J ∈ z.new, Normal z J)
    (routes : ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ L, Route z g J v L) :
    let state := world z (summary tr.ledger).1 tr.cuts
    ∃ w : Follow u sc π z, ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ X Y,
      Ready z (ParityInvariantNext.table w.toFollow) w.h J v X Y ∧
      Footprint state J (orig v) (X++Y) ∧
      gap z.dual.S (localKeys state z.dual.cs J) (post z w.h) z.dual.q (X++Y) = 0 := by
  obtain ⟨w,all⟩ := simultaneous tr base a sourceFree routes
  refine ⟨w,?_⟩
  intro J hj v
  obtain ⟨X,Y,r⟩ := all J hj v
  exact ⟨X,Y,r,footprint _ _ hj r,localBalance _ _ hj (sourceFree _ hj) r⟩

#print axioms allGates
#print axioms gatePerm
#print axioms arranged
#print axioms separated
#print axioms footprint
#print axioms coveredBelow
#print axioms localBalance
#print axioms initialized
end SinglePortFootprint
