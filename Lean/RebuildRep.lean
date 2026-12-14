import RebuildHistory
/-! BT1 through every structural history: the inverse-action coefficient
chart is transported explicitly, with no fresh inverse operation or
existential coefficient table at a local step. -/
namespace RebuildRep
open Lean.Grind ParityBud ParityBridge ParityLayout RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildGraft RebuildBorderShape RebuildBorder RebuildHistory

variable {F P X : Type} [Field F] [IntModule P] {s b : State F P}
  {A : X → Nat → F} {K : Nat → Nat → F} {rs : List X} {B N : List Nat} {k : Nat}

def D (w : World) := dr (w.keys.map w.t)
def E (w : World) := dc (w.keys.map w.t)

def BT1 (s : State F P) (A : X → Nat → F) (rs : List X)
    (B N : List Nat) (K : Nat → Nat → F) :=
  (ends s.w.G).Perm (B++N) ∧ Represents A rs B N (D s.w) (E s.w) s.M K

omit [Field F] [IntModule P] in
theorem concat (part : (ends s.w.G).Perm (B++N)) :
    ((B++D s.w)++(N++E s.w)).Perm s.w.panel :=
  (grouping _ _ _ _).trans (part.symm.append (split_dummy _))

omit [Field F] [IntModule P] in
theorem order (a : Ext s b k) : (D b.w).Perm (R s k::D s.w) ∧
    (E b.w).Perm (C s k::E s.w) := by
  unfold D E dr dc
  rw [a.wires]
  have p := a.keys.map s.w.t
  exact ⟨p.map Prod.fst,p.map Prod.snd⟩

omit [Field F] [IntModule P] in
theorem freshC (a : Ext s b k) : C s k ∉ E s.w := by
  intro e
  have t := (split_dummy (s.w.keys.map s.w.t)).mem_iff.mp (List.mem_append_right _ e)
  exact (fresh a).2.2 (List.mem_append_right _ t)

omit [IntModule P] in
def added (K : Nat → Nat → F) (s b : State F P) (k : Nat) :=
  ParityInsert.extendK b.M K (R s k) (C s k) (E s.w)

theorem addRep (a : Border s b k) (h : BT1 s A rs B N K) :
    BT1 b A rs B N (added K s b k) := by
  refine ⟨by rw [a.real]; exact h.1,?_⟩
  have same : Represents A rs B N (D s.w) (E s.w) (schur b.M (R s k) (C s k)) K := by
    apply ParityInsert.replace h.2
    intro i hi j hj
    have u := concat h.1
    exact a.sch _ (u.mem_iff.mp (List.mem_append_left _ hi)) _ (u.mem_iff.mp (List.mem_append_right _ hj))
  obtain ⟨r,c⟩ := order a.toExt
  exact ParityInsert.permute (ParityInsert.insert a.nz (freshC a.toExt) same) r.symm c.symm

theorem dropRep (a : Border s b k) (h : BT1 b A rs B N K) : BT1 s A rs B N K := by
  have part := h.1
  rw [a.real] at part
  refine ⟨part,?_⟩
  obtain ⟨r,c⟩ := order a.toExt
  apply ParityInsert.replace (ParityInsert.expand a.nz (freshC a.toExt)
    (ParityInsert.permute h.2 r c))
  intro i hi j hj
  have u := concat part
  exact (a.sch _ (u.mem_iff.mp (List.mem_append_left _ hi)) _ (u.mem_iff.mp (List.mem_append_right _ hj))).symm

omit [IntModule P] in
def repaired (K : Nat → Nat → F) (s : State F P) (k r : Nat) :=
  if s.w.S k (s.w.t k).1 then
    ParityInsertFlow.colsK K (E s.w) (bud s.w k)
      (ParityInsert.alpha (s.w.S k) s.M r (bud s.w k))
  else K

omit [IntModule P] in
theorem graftRep (h : BT1 s A rs B N K) (hk : k ∈ s.w.keys) (r : Nat) :
    BT1 (graft s k r) A rs B N (repaired K s k r) := by
  have n := (concat h.1).nodup_iff.mpr s.w.labels
  have nd := (List.nodup_append.mp (List.nodup_append.mp n).2.1).2.1
  refine ⟨h.1,?_⟩
  unfold graft repaired
  dsimp only
  split
  · rename_i m
    have col : bud s.w k ∈ E s.w := by
      rw [bud,ite_eq_left m]
      exact List.mem_map_of_mem (List.mem_map_of_mem hk)
    exact ParityInsertFlow.graft h.2 col nd r (sides hk).2
  rename_i m
  have row : bud s.w k ∈ D s.w := by
    rw [bud,ite_eq_right m]
    exact List.mem_map_of_mem (List.mem_map_of_mem hk)
  exact ParityInsertFlow.graft_row h.2 row r (sides hk).2

def adjust (K : Nat → Nat → F) (s b : State F P) : Op P → Nat → Nat → F
  | .graft k r => repaired K s k r
  | .add k => added K s b k
  | _ => K

theorem step {e : Op P} (h : BT1 s A rs B N K) (op : Edit s e b) :
    BT1 b A rs B N (adjust K s b e) := by
  cases op with
  | graft r hk => exact graftRep h hk r
  | add a => exact addRep a h
  | drop a => exact dropRep a h
  | charge => exact h

theorem sameReal {e : Op P} (op : Edit s e b) (i : Nat) (hi : i ∈ ends s.w.G) :
    b.p.a i = s.p.a i := by
  cases op with
  | graft => rfl
  | add a => exact a.oldA _ (List.mem_append_left _ hi)
  | drop a =>
    rw [a.real] at hi
    exact (a.oldA _ (List.mem_append_left _ hi)).symm
  | charge l δ => exact realUnchanged _ l δ hi

theorem history {es : List (Op P)} (r : Run s es b) (h : BT1 s A rs B N K) :
    (∃ K', BT1 b A rs B N K') ∧ ∀ i ∈ ends s.w.G, b.p.a i = s.p.a i := by
  induction r generalizing K with
  | nil => exact ⟨⟨_,h⟩,fun _ _ => rfl⟩
  | cons e _ ih =>
    obtain ⟨b,m⟩ := ih (step h e)
    refine ⟨b,?_⟩
    intro i hi
    rw [m _ (by rw [(fixed e).2]; exact hi),sameReal e _ hi]

#print axioms concat
#print axioms order
#print axioms freshC
#print axioms addRep
#print axioms dropRep
#print axioms graftRep
#print axioms step
#print axioms sameReal
#print axioms history

end RebuildRep
