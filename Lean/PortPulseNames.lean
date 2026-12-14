import PortPulseJournal

/-! Tags for *live* block keys. Only the elected leader gets a new tag;
all other surviving tags are unchanged. This simultaneously proves that
a block is charged as a child at most once and that a raw singleton can
be wrapped only once. -/
namespace PortPulse
open PortLedger
abbrev Label := Nat → Nat

def rename (g : Nat) (es : Calls) (label : Label) (tip : Nat) : Label :=
  fun k => if k=tip then next g es else label k

structure Stock (g : Nat) (es : Calls) (label : Label)
    (ks fresh idle : List Nat) : Prop extends Journal g es where
  bound : ∀ k∈ks,label k<next g es
  live : ∀ k∈ks,label k∉sons es
  assign : ∀ i∈ks,∀j∈ks,label i=label j → i=j
  raw : ∀ k∈fresh,label k<g
  prior : ∀ k∈idle,label k∉wakes es

variable {g i j tip : Nat} {es : Calls} {label : Label} {ks fresh idle ts white rest xs : List Nat}

theorem start (sub : ks ⊆ List.range g) (fade : fresh ⊆ ks) (idle : List Nat) :
    Stock g [] id ks fresh idle := by
  exact ⟨initial _,fun _ m=>List.mem_range.mp (sub m),fun _ _=>List.not_mem_nil,
    fun _ _ _ _ eq=>eq,fun _ m=>List.mem_range.mp (sub (fade m)),fun _ _=>List.not_mem_nil⟩

theorem Stock.wake (h : Stock g es label ks fresh idle) (scope : idle ⊆ ks)
    (p : i∈idle) (sub : rest ⊆ idle) (off : i∉rest) :
    Stock g (es++[discover (label i)]) label ks fresh rest := by
  have w : Write g es (discover (label i)) := by
    refine ⟨.inl rfl,⟨.nil,List.nil_subset _⟩,fun _ m=>False.elim (List.not_mem_nil m),
      List.nil_subset _,⟨by change [label i].Nodup;simp,?_⟩,?_,rfl,rfl⟩
    · intro u m
      rw [List.mem_singleton.mp m]
      exact List.mem_range.mpr (h.bound i (scope p))
    intro u m
    rw [List.mem_singleton.mp m]
    exact h.prior _ p
  refine ⟨h.toJournal.snoc w (.inr (by simp [discover,Outside.after])),?_,?_,h.assign,h.raw,?_⟩
  · rw [next_snoc];exact h.bound
  · rw [sons_snoc]
    change ∀ k∈ks,label k∉sons es++[]
    rw [List.append_nil]
    exact h.live
  rw [wakes_snoc]
  intro k a m
  rcases List.mem_append.mp m with seen|seen
  · exact h.prior _ (sub a) seen
  exact off (h.assign _ (scope (sub a)) _ (scope p) (List.mem_singleton.mp seen) ▸ a)

structure Merge (tip : Nat) (xs ks fresh : List Nat) : Prop where
  distinct : xs.Nodup
  inScope : xs ⊆ ks
  leader : tip∈xs
  legal : 2≤xs.length ∨ tip∈fresh

theorem Merge.nonempty (m : Merge tip xs ks fresh) (label : Label) : xs.map label≠[] := by
  intro no
  have e := List.map_eq_nil_iff.mp no
  exact List.not_mem_nil (e ▸ m.leader : tip∈([] : List Nat))

def fold (g : Nat) (es : Calls) (label : Label) (xs : List Nat) :=
  make (next g es) (xs.map label)

theorem Merge.born (m : Merge tip xs ks fresh) (g : Nat) (es : Calls) (label : Label) :
    (fold g es label xs).create=[next g es] := children_born _ (m.nonempty _)

theorem Stock.write (h : Stock g es label ks fresh idle) (m : Merge tip xs ks fresh) :
    Write g es (fold g es label xs) := by
  unfold fold
  refine ⟨.inr (m.born _ _ _),?_,?_,?_,⟨.nil,List.nil_subset _⟩,
    fun _ p=>False.elim (List.not_mem_nil p),rfl,rfl⟩
  · rw [children_make]
    constructor
    · exact List.pairwise_map.mpr (m.distinct.imp_of_mem
        (fun a b ne eq=>ne (h.assign _ (m.inScope a) _ (m.inScope b) eq)))
    intro k p
    obtain ⟨i,a,rfl⟩ := List.mem_map.mp p
    exact List.mem_range.mpr (h.bound _ (m.inScope a))
  · rw [children_make]
    intro k p;obtain ⟨i,a,rfl⟩ := List.mem_map.mp p
    exact h.live _ (m.inScope a)
  match xs with
  | [] => exact List.nil_subset _
  | [k] =>
    have eq : tip=k := List.mem_singleton.mp m.leader
    have f : tip∈fresh := m.legal.resolve_left (by simp)
    rw [eq] at f
    intro i p
    rw [List.mem_singleton.mp p]
    exact List.mem_range.mpr (h.raw _ f)
  | _::_::_ => exact List.nil_subset _

theorem Stock.merge (h : Stock g es label ks fresh idle) (m : Merge tip xs ks fresh)
    (apart : ∀ k∈ts, k≠tip → k∈ks ∧ k∉xs)
    (fade : ∀ k∈white,k∈fresh ∧ k≠tip)
    (fewer : rest ⊆ idle) :
    Stock g (es++[fold g es label xs]) (rename g es label tip) ts white rest := by
  have high := m.born g es label
  have spent : next g es∉sons es :=
    fun p => Nat.lt_irrefl _ (List.mem_range.mp (h.consumed.2 p))
  have small (i) (p : i∈ts) (ne : i≠tip) := h.bound i (apart _ p ne).1
  refine ⟨h.toJournal.snoc (h.write m) (.inl (by rw [high];simp)),?_,?_,?_,?_,?_⟩
  · rw [next_snoc,high,List.length_singleton]
    intro k p
    unfold rename
    split
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (small k p (by assumption))
  · rw [sons_snoc,fold,children_make]
    intro i p
    unfold rename
    split
    · intro a
      rcases List.mem_append.mp a with seen|seen
      · exact spent seen
      obtain ⟨j,b,eq⟩ := List.mem_map.mp seen
      exact Nat.ne_of_lt (h.bound j (m.inScope b)) eq
    rename_i ne
    have prior := apart i p ne
    intro a
    rcases List.mem_append.mp a with seen|seen
    · exact h.live _ prior.1 seen
    obtain ⟨j,b,eq⟩ := List.mem_map.mp seen
    have e := h.assign j (m.inScope b) i prior.1 eq
    exact prior.2 (e ▸ b)
  · intro i p j q
    unfold rename
    split <;> split
    · rename_i a b;exact fun _=>a.trans b.symm
    · rename_i a b
      exact fun eq => False.elim (Nat.ne_of_lt (small j q b) eq.symm)
    · rename_i a b
      exact fun eq => False.elim (Nat.ne_of_lt (small i p a) eq)
    rename_i a b
    exact h.assign i (apart _ p a).1 j (apart _ q b).1
  · intro k p
    have l := fade k p
    simp only [rename,l.2,↓reduceIte]
    exact h.raw _ l.1
  · rw [wakes_snoc]
    change ∀ k∈rest,rename g es label tip k∉wakes es++[]
    rw [List.append_nil]
    intro k p
    unfold rename
    split
    · exact fun j => Nat.lt_irrefl _ (List.mem_range.mp (h.seen.2 j))
    exact h.prior k (fewer p)

#print axioms Stock.wake
#print axioms Stock.merge
end PortPulse
