import LocalShieldBirth
/-! Shield propagation through arbitrary payment and retirement, using actual masks and the symmetric BT2 impulse law. -/
namespace LocalShield
open LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  {x y : Nat} {w : World}
  {b c : State F P} {f g : Nat → Nat} {B N ks : List Nat} {j k : Nat}
open LocalOne RebuildGateMove RebuildGateBirth RebuildSegment
variable {M : Nat → Nat → F} {i : Nat}
open RebuildDropDual RebuildRetire ParityOptimal

def Passive (w : World) (J k v : Nat) :=
  ∃ t, ∀ i, w.S J i = true → w.S k i = t ∧ i ≠ v

theorem inert (u : Uniform w J k) (sl : slot w k i) : Passive w J k i := by
  obtain ⟨t,h⟩ := u
  exact ⟨t,fun _ m => ⟨(h _ m).1,fun eq => (h _ m).2 (eq.symm ▸ sl)⟩⟩

theorem ownPassive (m : J ∈ w.keys) : Passive w J J (bud w J) :=
  ⟨true,fun _ h => ⟨h,fun eq => Bool.false_ne_true ((sides m).2.symm.trans (eq ▸ h))⟩⟩

omit [Field F] [LE P] [LT P] in
theorem stationary (p : Prices P) (δ : P)
    (par : Passive w J H (tip w H)) (kids : ∀ k ∈ ks, Passive w J k (bud w k))
    (inside : w.S J x = true) : (move w H ks δ p).a x = p.a x := by
  obtain ⟨_,h⟩ := par
  have m := (h _ inside).2
  have z : pop (isBud w x) ks = 0 := by
    apply (ParityTight.zero _).mpr
    intro k a e
    obtain ⟨_,b⟩ := kids _ a
    exact (b _ inside).2 (of_decide_eq_true e)
  have t := RebuildSlack.newPrice w p δ H ks x
  simp only [isTip,m,z,decide_false,Bool.toNat_false,copies] at t
  grind only

omit [Field F] [LE P] [LT P] in
theorem constantSep (l : Layer s.w H ks) (δ : P)
    (par : Passive s.w J H (tip s.w H)) (kids : ∀ k ∈ ks, Passive s.w J k (bud s.w k))
    (ix : s.w.S J x = true) (iy : s.w.S J y = true) :
    sep s.w.S (paid s H ks δ).p.q s.cs x y = sep s.w.S s.p.q s.cs x y := by
  obtain ⟨_,h⟩ := par
  have same := (h _ ix).1.trans (h _ iy).1.symm
  have z : pop (splitAt s.w x y) ks = 0 := by
    apply (ParityTight.zero _).mpr
    intro k a
    obtain ⟨_,b⟩ := kids _ a
    simp [splitAt,(b _ ix).1,(b _ iy).1]
  have t := newSep s.p δ x y l s.nd s.keys
  rw [z,show splitAt s.w x y H = false by simp [splitAt,same]] at t
  simp only [Bool.toNat_false,copies] at t
  simp only [paid]
  grind only

omit [LE P] [LT P] in
theorem survivesPay (l : Layer s.w H ks) (δ : P) (m : J ∈ s.w.keys)
    (par : Passive s.w J H (tip s.w H)) (kids : ∀ k ∈ ks, Passive s.w J k (bud s.w k))
    (r : Inner s J x) : Inner (paid s H ks δ) J x := by
  refine ⟨r.real,r.inside,⟨r.marked.1,?_⟩,r.shield⟩
  change sep s.w.S (paid s H ks δ).p.q s.cs (tip s.w J) x =
    (move s.w H ks δ s.p).a (tip s.w J) + (move s.w H ks δ s.p).a x
  rw [constantSep (s:=s) l δ par kids (sides m).1 r.inside,
    stationary s.p δ par kids (sides m).1,stationary s.p δ par kids r.inside,r.marked.2]

omit [LT P] in
theorem survivesDrop (hk : k ∈ s.w.keys) (v : Healthy s) (z : s.p.q k = 0)
    (m : J ∈ s.w.keys) (ne : J ≠ k)
    (u : Uniform s.w J k) (r : Inner s J x) : Inner (retired s k hk) J x := by
  let b := retired s k hk
  have x0 : x ∈ b.w.panel := List.mem_append_left _ r.real
  have jm : J ∈ b.w.keys := s.w.unique.mem_erase_iff.mpr ⟨ne,m⟩
  have t : tip s.w J ∈ b.w.panel :=
    List.mem_append_right _ (slotEnd (w:=b.w) jm (tipSlot _ _))
  have fixed (i) (h : i ∈ b.w.panel) : Touch b.M x i ↔ Touch s.M x i :=
    fixedBy u r.inside r.shield
      (fun diff => (dropEffect hk (v.guards _ hk) x0 h diff).1)
      (fun diff => (dropEffect hk (v.guards _ hk) h x0 diff).1)
  refine ⟨r.real,r.inside,⟨((fixed _ t).mpr r.marked.1.symm).symm,?_⟩,?_⟩
  · have sepEq := separations (RebuildRetire.border hk v.valid v.coherent
      (guarded hk v.guards) z) (tip s.w J) x
    exact sepEq.symm.trans r.marked.2
  intro i e
  have hi := e.elim (fun t => (supported hk _ _ t).2) (fun t => (supported hk _ _ t).1)
  exact r.shield _ ((fixed i hi).mp e)

#print axioms inert
#print axioms ownPassive
#print axioms stationary
#print axioms constantSep
#print axioms survivesPay
#print axioms survivesDrop

end LocalShield
