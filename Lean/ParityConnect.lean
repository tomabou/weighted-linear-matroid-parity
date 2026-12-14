import ParityConnectLabels

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Turn a two-arm route into the input required by the augmentation theorem.
The inputs are the partition and cut witnesses on the original exchange,
the old BT2 constraints, and the marked incidences of the reserved pairs.
No target orientation, matching, geometry, copy schedule, or Plan is assumed. -/
namespace ParityConnect
open Lean.Grind ParityPeelPass ParityConnectGate ParityConnectSlots ParityConnectLabels
  ParityBud ParityBridge ParityBR ParityAugment ParityPeelMixed
variable {V K F P R : Type} [Field F] [DecidableEq V] [IntModule P] [LE P] [LT P]
    [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {B N B' N' D E U W H L Z : List V} {old new : List K}
    {g : K → Gate V} {M K₀ : V → V → F} {G : Graph V} {f : ParityPD.Frame V}
    {A : R → V → F} {rs : List R}

def reserved (S : K → V → Bool) (g : K → Gate V) (X Y : List V) (new : List K) :=
  new.map (prepare S g X Y)

structure Board (d : ParityTight.Dual G (ParityNonzero.edge M (B++(D++U)) (N++(E++W))) K P)
    (B' N' H L Z : List V) (g : K → Gate V) (old new : List K) : Prop where
  labels : Layout B N B' N' D E U W ((new.map g).map Gate.col) ((new.map g).map Gate.row) H L Z
  rows : (old.map g).map Gate.row = D
  cols : (old.map g).map Gate.col = E
  cuts : Scan d.S d.q d.cs g (L++U) (Z++W) old new
  bt2 : ∀ k ∈ old, Secure M (g k)
  df3 : ∀ k ∈ old, sep d.S d.q d.cs (g k).row (g k).col = d.h (g k).row + d.h (g k).col

variable {d : ParityTight.Dual G (ParityNonzero.edge M (B++(D++U)) (N++(E++W))) K P}
  (z : Board d B' N' H L Z g old new)
include z

omit [DecidableEq V] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem relabel :
    let ys := reserved d.S g (L++U) (Z++W) new
    Layout B N B' N' D E U W (ys.map Gate.col) (ys.map Gate.row) H L Z := by
  intro ys
  have p : (ys.map Gate.col ++ ys.map Gate.row).Perm
      ((new.map g).map Gate.col ++ (new.map g).map Gate.row) :=
    List.perm_append_comm.trans ((sameNames d.S g (L++U) (Z++W) new).trans List.perm_append_comm)
  exact { z.labels with nd := (p.append_left _).nodup_iff.mpr z.labels.nd }

omit [DecidableEq V] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem exterior {k : K} (hk : k ∈ old) :
    let ys := reserved d.S g (L++U) (Z++W) new
    ∀ i ∈ ys.map Gate.col ++ ys.map Gate.row, ¬inside (g k) i := by
  intro ys i hi
  have out (p : Gate V) (hp : p ∈ ys) : ¬inside (g k) p.row ∧ ¬inside (g k) p.col := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have ord := (List.pairwise_append.mp (order z.cuts)).2.2 k hk j hj
    have a := z.cuts.ports k (List.mem_append.mpr (.inl hk))
    have b := z.cuts.ports j (List.mem_append.mpr (.inr hj))
    have r := laterOutside z.cuts.lam (carried (X:=L++U) (Y:=Z++W) a) (carried b) ord
    rwa [retained z.cuts hk] at r
  rcases List.mem_append.mp hi with h|h
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact (out _ hp).2
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact (out _ hp).1

omit [DecidableEq V] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem sizePlan (size : (L++U).length = (Z++W).length) :
    ParityAugPrice.Plan d M B N B' N' H D E U W L Z
      (old.map g) (reserved d.S g (L++U) (Z++W) new) := by
  let ys := reserved d.S g (L++U) (Z++W) new
  have a := relabel z
  have b := labels a
  have p := support a M
  have nd : (names ((old++new).map g)).Nodup := by
    rw [List.map_append]
    exact dummies z.labels z.rows z.cols rfl rfl
  refine ⟨b,?_,z.rows ▸ List.Perm.refl _,z.cols ▸ List.Perm.refl _,?_,separate a,
    orient z.cuts size,p,?_,?_,?_,?_,cover z.cuts⟩
  · refine ⟨?_,?_,?_,?_,?_,before z.cuts nd⟩
    · intro t ht
      rw [←z.rows,←z.cols]
      exact ⟨List.mem_map_of_mem ht,List.mem_map_of_mem ht⟩
    · exact fun _ ht => ⟨List.mem_map_of_mem ht,List.mem_map_of_mem ht⟩
    · exact fun j hj => separate a j (by simp [hj])
    · intro t ht
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
      exact z.bt2 k hk
    · intro t ht
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
      refine away a (g k) ?_ (exterior z hk)
      intro i hi hit
      exact (ParityTight.zero _).mp (z.cuts.missed _ hk) _ hi
        ((z.cuts.ports k (List.mem_append.mpr (.inl hk))).same i |>.mp hit)
  · exact fun _ ht => fresh a _ (List.mem_map_of_mem ht)
  · exact fun _ hi _ hj ne => .inl ⟨hi,hj,ne⟩
  · intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    exact z.df3 _ hk
  · intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    exact geom z.cuts.lam (carried (z.cuts.ports _ (List.mem_append.mpr (.inr hk))))
  · intro t ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact shape (z.cuts.ports _ (List.mem_append.mpr (.inl hk)))
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact shape (carried (z.cuts.ports _ (List.mem_append.mpr (.inr hk))))

theorem plan (r : Route G f (L++U) (Z++W)) :
    ParityAugPrice.Plan d M B N B' N' H D E U W L Z
      (old.map g) (reserved d.S g (L++U) (Z++W) new) :=
  sizePlan z (old_minor r d (support (relabel z) M) (basic (labels (relabel z)))).1

theorem round (base : Basis A rs B) (rep : Represents A rs B N (D++U) (E++W) M K₀)
    (r : Route G f (L++U) (Z++W)) :
    ParityRound.Output d A rs M B N B' N' D E U W L Z
      (old.map g) (reserved d.S g (L++U) (Z++W) new) :=
  ParityRound.route d (plan z r) base rep r

#print axioms relabel
#print axioms exterior
#print axioms sizePlan
#print axioms plan
#print axioms round
end ParityConnect
