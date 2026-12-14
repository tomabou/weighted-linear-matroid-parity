import LocalOnePP
/-! Concrete transport of all real prices and of the positive cut family across a postorder reduction; composable by function composition. -/
namespace LocalOne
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

structure Transfer (s b : State F P) (f : Nat → Nat) : Prop where
  inj : Function.Injective f
  real : b.w.G = s.w.G
  prices : ∀ i ∈ ends s.w.G, b.p.a i = s.p.a i
  active : (s.w.keys.map f).Perm b.w.keys
  charged : (s.cs.map f).Perm b.cs
  oldPrice : ∀ j ∈ s.cs, b.p.q (f j) = s.p.q j
  mask : ∀ j ∈ s.cs, keep s j → ∀ i ∈ ends s.w.G, b.w.S (f j) i = s.w.S j i
  still : ∀ j ∈ s.cs, j ∉ s.w.keys → f j = j

omit [Field F] [LE P] [LT P] in
theorem Transfer.id (s : State F P) : Transfer s s _root_.id :=
  ⟨fun _ _ h => h,rfl,fun _ _ => rfl,by simp,by simp,fun _ _ => rfl,
    fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩

omit [Field F] [LE P] [LT P] in
theorem Transfer.trans (r : Transfer s b f) (t : Transfer b c g) :
    Transfer s c (g ∘ f) := by
  have mem (j) (m : j ∈ s.cs) := r.charged.mem_iff.mp (List.mem_map_of_mem (f:=f) m)
  refine ⟨t.inj.comp r.inj,t.real.trans r.real,fun i m =>
    (t.prices i (by rw [r.real]; exact m)).trans (r.prices i m),
    by rw [←List.map_map]; exact (r.active.map g).trans t.active,
    by rw [←List.map_map]; exact (r.charged.map g).trans t.charged,
    fun j m => (t.oldPrice _ (mem j m)).trans (r.oldPrice j m),?_,?_⟩
  · intro j m k i h
    have kb : keep b (f j) := k.elim
      (fun u => .inl (r.active.mem_iff.mp (List.mem_map_of_mem u)))
      (fun nz => .inr (by rw [r.oldPrice j m]; exact nz))
    exact (t.mask _ (mem j m) kb _ (by rw [r.real]; exact h)).trans (r.mask j m k _ h)
  intro j m absent
  have off : f j ∉ b.w.keys := by
    intro h
    obtain ⟨k,u,e⟩ := List.mem_map.mp (r.active.mem_iff.mpr h)
    exact absent (r.inj e ▸ u)
  exact (t.still _ (mem j m) off).trans (r.still j m absent)

def flipAt (s : State F P) (H j : Nat) :=
  if j = H then key s else if j = key s then H else j

omit [Field F] [IntModule P] [LE P] [LT P] in
theorem flipped (s : State F P) (H : Nat) : Function.Injective (flipAt s H) := by
  intro i j h
  unfold flipAt at h
  split at h <;> split at h <;> grind

omit [Field F] [IntModule P] [LE P] [LT P] in
theorem changes (h : H ∈ ks) (d : ks.Nodup) (n : key s ∉ ks) :
    (ks.map (flipAt s H)).Perm ((key s::ks).erase H) := by
  have ne : key s ≠ H := fun eq => n (eq.symm ▸ h)
  have same : (ks.erase H).map (flipAt s H) = (ks.erase H).map _root_.id := by
    apply List.map_congr_left
    intro j m
    have a := d.mem_erase_iff.mp m
    have z : j ≠ key s := fun eq => n (eq ▸ a.2)
    simp [flipAt,a.1,z]
  have p := (List.perm_cons_erase h).map (flipAt s H)
  rw [List.map_cons,same,List.map_id,show flipAt s H H = key s by simp [flipAt]] at p
  rw [List.erase_cons_tail (by simpa using ne)]
  exact p

variable [DecidableEq F] [DecidableEq P] [DecidableLE P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] (sc : Scalars P)
  (e : Entrance s rs H d) (u : Wrapped e) (p : (ends s.w.G).Perm (B++N))
  (a : Axis s B N) (nd : rs.Nodup)

include u p a nd in
theorem transport {T : Type} {A : T → Nat → F} {rows : List T} {K : Nat → Nat → F}
    (rep : BT1 s A rows B N K) (all : ∀ J ∈ rs, Known s J) :
    Transfer s (finish e sc) (flipAt s H) := by
  have h := (layer e.work).root
  have fixed (j) (m : j ∈ s.cs) (ne : j ≠ H) : flipAt s H j = j := by
    have z : j ≠ key s := fun eq => unused s (eq ▸ m)
    simp [flipAt,ne,z]
  refine ⟨flipped _ _,rfl,(settlement e sc u p a nd rep all).2.2.2.1,
    changes h s.w.unique (fun m => unused s (s.keys m)),changes (s.keys h) s.nd (unused s),
    ?_,?_,fun _ m o => fixed _ m (fun eq => o (eq.symm ▸ h))⟩
  · intro j m
    by_cases le : j = H
    · subst j
      rw [show flipAt s H H = key s by simp [flipAt],paidChild e sc u p a]
    have no : j ∉ children (result e).w H :=
      fun o => unused s (uniqueChild e sc u o ▸ m)
    rw [fixed j m le,newPrice e sc u p a,ite_eq_right le,ite_eq_right no,oldCut e m]
  intro j m k i inG
  have live : i ∈ s.w.panel := List.mem_append_left _ inG
  by_cases le : j = H
  · subst j
    rw [show flipAt s H H = key s by simp [flipAt]]
    change (result e).w.S (key s) i = _
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun t => (oldMask e h live).symm.trans (childBelow e _ t),
      fun t => (oldAt e live).trans (u.includes _ inG t)⟩
  rw [fixed j m le]
  change cuts s H (portion e) (up e) j i = _
  rw [existing m k,fix live]

#print axioms Transfer.id
#print axioms Transfer.trans
#print axioms flipped
#print axioms changes
#print axioms transport

end LocalOne
