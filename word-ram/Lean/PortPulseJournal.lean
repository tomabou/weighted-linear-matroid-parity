import PortPulseForest

/-! The one unfinished external call, if any, is always last. Extending
an unfinished call never retracts any spent item. All previous children
remain spent, while fresh children must really be live roots. -/
namespace PortPulse
open PortLedger
open FiveScanOuter (Chain)
variable {g n i : Nat} {es : Calls} {o : Outside}

def pause : Outside := ⟨.idle,[],[],[]⟩
def waiting (g : Nat) (es : Calls) := book g (es++[pause])
def discover (i : Nat) : Outside := ⟨.idle,[],[i],[]⟩
def make (n : Nat) (xs : List Nat) : Outside :=
  ⟨match xs with
     | [] => .idle
     | [x] => .wrap n x
     | x::y::zs => .join n x y zs, [],[],[]⟩

theorem children_make (n : Nat) (xs : List Nat) :
    (make n xs).sons=xs := by
  match xs with
  | [] | [_] | _::_::_ => rfl

theorem children_born (n : Nat) {xs : List Nat} (ne : xs≠[]) :
    (make n xs).create=[n] := by
  match xs with
  | [] => exact False.elim (ne rfl)
  | [_] | _::_::_ => rfl

def active (o : Outside) := o.create≠[] ∨ o.after≠[]

structure Journal (g : Nat) (es : Calls) : Prop extends Caps g es where
  charged : ∀ o∈es, active o

theorem initial (g : Nat) : Journal g [] :=
  ⟨⟨rfl,⟨.nil,List.nil_subset _⟩,List.nil_subset _,⟨.nil,List.nil_subset _⟩,rfl,rfl⟩,
   fun _ m=>False.elim (List.not_mem_nil m)⟩

structure Write (g : Nat) (es : Calls) (o : Outside) : Prop where
  creation : o.create=[] ∨ o.create=[next g es]
  consumed : UniqueIn o.sons (List.range (next g es))
  unused : ∀ i∈o.sons, i∉sons es
  single : line o.event ⊆ List.range g
  discovered : UniqueIn o.discovered (List.range (next g es))
  unseen : ∀ i∈o.discovered, i∉wakes es
  drops : o.drops=[]
  promote : o.promoted=[]

theorem Write.empty : Write g es pause :=
  ⟨.inl rfl,⟨.nil,List.nil_subset _⟩,fun _ m=>False.elim (List.not_mem_nil m),
   List.nil_subset _,⟨.nil,List.nil_subset _⟩,fun _ m=>False.elim (List.not_mem_nil m),rfl,rfl⟩

theorem roots_snoc : roots (es++[o])=roots es++o.create := by
  simp [roots]
theorem sons_snoc : sons (es++[o])=sons es++o.sons := by
  simp [sons]
theorem wakes_snoc : wakes (es++[o])=wakes es++o.discovered := by
  simp [wakes]
theorem next_snoc : next g (es++[o])=next g es+o.create.length := by
  rw [next,roots_snoc,List.length_append,next,Nat.add_assoc]

private theorem addUnique {xs ys : List Nat} (a : UniqueIn xs (List.range n))
    (b : UniqueIn ys (List.range n)) (apart : ∀ i∈ys, i∉xs) (k : Nat) :
    UniqueIn (xs++ys) (List.range (n+k)) := by
  refine ⟨List.nodup_append.mpr ⟨a.1,b.1,?_⟩,?_⟩
  · rintro i x j y rfl;exact apart _ y x
  intro i m
  exact List.mem_range.mpr (Nat.lt_of_lt_of_le
    (List.mem_range.mp (List.append_subset.mpr ⟨a.2,b.2⟩ m)) (Nat.le_add_right _ _))

theorem Caps.snoc (h : Caps g es) (w : Write g es o) : Caps g (es++[o]) := by
  constructor
  · rw [roots_snoc,List.length_append]
    rcases w.creation with e|e
    · rw [e,List.append_nil,List.length_nil,Nat.add_zero];exact h.issued
    rw [e,List.length_singleton,List.range'_1_concat]
    exact congrArg (· ++ [next g es]) h.issued
  · rw [sons_snoc,next_snoc]
    exact addUnique h.consumed w.consumed w.unused _
  · unfold leaves
    rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact List.append_subset.mpr ⟨h.singles,w.single⟩
  · rw [wakes_snoc,next_snoc]
    exact addUnique h.seen w.discovered w.unseen _
  · rw [List.flatMap_append,h.drops,List.flatMap_cons,w.drops];rfl
  · rw [List.flatMap_append,h.promote,List.flatMap_cons,w.promote];rfl

theorem Journal.snoc (h : Journal g es) (w : Write g es o) (ac : active o) :
    Journal g (es++[o]) := by
  refine ⟨h.toCaps.snoc w,?_⟩
  intro i m
  rcases List.mem_append.mp m with l|r
  · exact h.charged _ l
  rw [List.mem_singleton.mp r];exact ac

private theorem edges {xs : Calls} (good : ∀ o∈xs, active o)
    {ys : Calls} (ok : Chain (Gap Outside.create Outside.after) ys) :
    Chain (Gap Outside.create Outside.after) (xs++ys) := by
  induction xs with
  | nil => exact ok
  | cons x xs ih =>
    have tail := ih (fun o m=>good _ (List.mem_cons_of_mem _ m))
    rw [List.cons_append]
    cases e : xs++ys with
    | nil => exact True.intro
    | cons y zs =>
      rw [e] at tail
      exact ⟨(good x List.mem_cons_self).imp_right Or.inr,tail⟩

theorem Journal.valid (h : Journal g es) : Valid g (book g es) := by
  have ok := edges h.charged (ys:=[]) True.intro
  rw [List.append_nil] at ok
  exact h.toCaps.valid ok

theorem Journal.pending (h : Journal g es) : Valid g (waiting g es) :=
  (h.toCaps.snoc Write.empty).valid (edges h.charged True.intro)

theorem parent_count : (cuts (book g es).last).length=(roots es).length :=
  (bornPerm g es).length_eq.symm

theorem completed : created (book g (es++[o]))=created (waiting g es)+o.create.length := by
  change (roots (es++[o])).length+0=(roots (es++[pause])).length+0+_
  rw [roots_snoc,roots_snoc,List.length_append,List.length_append]
  rfl

theorem grow : PortBirth.Grow (waiting g es) (book g (es++[o])) := by
  have esc : expanded (waiting g es)≤expanded (book g (es++[o])) := by
    change ((es++[pause]).flatMap Outside.drops).length+0≤((es++[o]).flatMap Outside.drops).length+0
    rw [List.flatMap_append,List.flatMap_append,List.length_append,List.length_append]
    exact Nat.add_le_add_left (Nat.zero_le _) _
  refine ⟨by simp [book,waiting],rfl,Nat.add_le_add ?_ esc,esc,Nat.le_refl _,?_⟩
  · change (sons (es++[pause])).length+0≤(sons (es++[o])).length+0
    rw [sons_snoc,sons_snoc,List.length_append,List.length_append]
    exact Nat.add_le_add_left (Nat.zero_le _) _
  unfold waiting
  rw [parent_count,parent_count,roots_snoc,roots_snoc,List.length_append,List.length_append]
  exact Nat.add_le_add_left (Nat.zero_le _) _

#print axioms Journal.pending
#print axioms Journal.snoc
#print axioms grow
end PortPulse

