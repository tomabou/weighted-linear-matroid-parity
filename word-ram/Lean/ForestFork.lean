import ForestSelect

/-!
A common-block fork which is valid with arbitrarily many senders
per non-root block. In the two-outlet case the common block is
retained in the contraction. No claim that it must be a source.
-/
namespace ForestLine.Executable
open ParityGuard ParityUnits ParityGrowthFork ParitySenderTrack

variable {Q : Type} {g : Frame Nat Nat Q} {b : Units g Nat}
  {x y i j : Nat} {xs ys : List Nat} {c : Cutout}

structure Fork (b : Units g Nat) (x y : Nat) (c : Cutout) : Prop where
  left : Way b c.i c.xs x
  right : Way b c.j c.ys y
  share : g.block c.i = g.block c.j
  nonempty : 0 < c.xs.length + c.ys.length
  unique : ((c.xs ++ c.ys.reverse).map g.block).Nodup
  above : ∀ k ∈ (c.xs ++ c.ys.reverse).map g.block, b.depth (g.block c.i) < b.depth k

theorem branch (p : Way b i xs x) (q : Way b j ys y)
    (base : g.block i = g.block j) (ne : g.block x ≠ g.block y)
    (split : i = j → ∀ a as d ds, xs = a::as → ys = d::ds → g.block a ≠ g.block d) :
    Fork b x y ⟨i,j,xs,ys⟩ := by
  refine ⟨p,q,base,?_,?_,?_⟩
  · cases p <;> cases q
    · contradiction
    all_goals simp <;> omega
  · rw [List.map_append,List.map_reverse,List.nodup_append]
    refine ⟨simple p,(List.reverse_perm _).nodup_iff.mpr (simple q),?_⟩
    intro k mk l ml e
    subst l
    exact apart p q base split mk (List.mem_reverse.mp ml)
  · intro k mk
    rw [List.map_append,List.map_reverse,List.mem_append,List.mem_reverse] at mk
    rcases mk with a|a
    · exact higherThan p a
    · rw [base]
      exact higherThan q a

theorem trimFork (p : Way b i xs x) (q : Way b j ys y)
    (base : g.block i = g.block j) (ne : g.block x ≠ g.block y) :
    Fork b x y (trim g.block i j xs ys) := by
  induction p generalizing j ys with
  | @last i si =>
    exact branch (.last si) q base ne (by simp)
  | @next i a us x sa ea p ih =>
    cases q with
    | @last j sj => exact branch (.next sa ea p) (.last sj) base ne (by simp)
    | @next j d vs y sd ed q =>
      by_cases same : g.block a = g.block d
      · rw [trim,ite_eq_left same]
        exact ih q same ne
      rw [trim,ite_eq_right same]
      refine branch (.next sa ea p) (.next sd ed q) base ne ?_
      intro _ c cs f fs l r
      cases l
      cases r
      exact same

def Cutout.keys (c : Cutout) (f : Nat → Nat) :=
  let ks := (c.xs ++ c.ys.reverse).map f
  if c.i = c.j then ks else f c.i :: ks

def Cutout.leader (c : Cutout) (f : Nat → Nat) := (c.keys f).headD 0

def Cutout.fuse (c : Cutout) (f : Nat → Nat) (x : Nat) :=
  if f x ∈ c.keys f then c.leader f else f x

theorem pointOn {z : Nat} (p : Way b i xs x) (m : z ∈ xs) : g.role z = .plus := by
  induction p with
  | last => simp at m
  | next s _ _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact s
    exact ih m

#print axioms branch
#print axioms trimFork
#print axioms pointOn

namespace Fork
variable (h : Fork b x y c)
include h

theorem keys : (c.keys g.block).Nodup := by
  unfold Cutout.keys
  dsimp only
  split
  · exact h.unique
  exact List.nodup_cons.mpr ⟨fun e => Nat.lt_irrefl _ (h.above _ e), h.unique⟩

theorem size : (c.keys g.block).length =
    c.xs.length + c.ys.length + if c.i = c.j then 0 else 1 := by
  have := h.nonempty
  by_cases e : c.i = c.j <;> simp [Cutout.keys,e]

theorem positive : 0 < (c.keys g.block).length := by
  rw [h.size]
  exact Nat.lt_of_lt_of_le h.nonempty (Nat.le_add_right ..)

theorem leader : c.leader g.block ∈ c.keys g.block := by
  have pos := h.positive
  unfold Cutout.leader
  cases e : c.keys g.block with
  | nil => simp [e] at pos
  | cons => exact List.mem_cons_self

theorem points {k : Nat} (m : k ∈ c.keys g.block) :
    ∃ z, g.role z = .plus ∧ g.block z = k := by
  have d : k ∈ (c.xs ++ c.ys.reverse).map g.block ∨ k = g.block c.i := by
    unfold Cutout.keys at m
    dsimp only at m
    split at m
    · exact .inl m
    exact (List.mem_cons.mp m).symm
  rcases d with m|rfl
  · rw [List.map_append,List.map_reverse,List.mem_append,List.mem_reverse] at m
    rcases m with m|m
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      exact ⟨z,pointOn h.left hz,rfl⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    exact ⟨z,pointOn h.right hz,rfl⟩
  exact ⟨c.i,ParitySenderTrack.start h.left,rfl⟩

theorem single (e : (c.keys g.block).length = 1) :
    c.i = c.j ∧ c.xs.length + c.ys.length = 1 := by
  have pos := h.nonempty
  rw [h.size] at e
  split at e <;> simp_all <;> omega

theorem adjacent :
    (b.prev (g.block x) = some y ∨ b.prev (g.block y) = some x) ↔
      (c.keys g.block).length = 1 := by
  constructor
  · intro m
    have d := h.unique
    rw [List.map_append,List.map_reverse,List.nodup_append] at d
    rw [h.size]
    rcases m with m|m
    · obtain ⟨eq,l,r⟩ := together h.left h.right h.share
        (fun _ a b => d.2.2 _ a _ (List.mem_reverse.mpr b) rfl) m
      simp [eq,l,r]
    obtain ⟨eq,l,r⟩ := together h.right h.left h.share.symm
      (fun _ a b => d.2.2 _ b _ (List.mem_reverse.mpr a) rfl) m
    simp [eq,l,r]
  intro m
  obtain ⟨eq,n⟩ := h.single m
  have cut : Cut b x y c.i c.j c.xs c.ys :=
    ⟨h.left,h.right,h.share,fun ne => False.elim (ne eq),h.nonempty,h.unique,h.above⟩
  exact (ParityGrowthFork.adjacent cut).mpr ⟨eq,n⟩

#print axioms keys
#print axioms size
#print axioms positive
#print axioms leader
#print axioms points
#print axioms single
#print axioms adjacent

end Fork
end ForestLine.Executable
