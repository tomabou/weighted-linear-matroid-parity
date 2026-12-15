import PortBirth

/-! Actual chronological fold forest.  IDs 0,...,g-1 are original paired
line IDs. A new node gets the next ID (regardless of which physical
representative was recycled). The order of children in each fork is the
order in the actual cut, not a bound on its arity. -/
namespace PortPulse
open PortLedger
open FiveRoundsLedger (Family Fork nodes below kids)
open FiveScanOuter (Chain)

def wraps : Event → List (Nat × Nat)
  | .wrap i j => [(i,j)]
  | _ => []

def forks : Event → List Fork
  | .join i j k cs => [⟨i,j,k,cs⟩]
  | _ => []

abbrev Calls := List Outside

def family (g : Nat) (es : Calls) : Family :=
  ⟨List.range g, es.flatMap (fun o=>wraps o.event), es.flatMap (fun o=>forks o.event)⟩

def book (g : Nat) (es : Calls) : Record :=
  ⟨⟨[],[],[]⟩, family g es, es, [], List.range g, []⟩

def roots (es : Calls) := es.flatMap Outside.create
def sons (es : Calls) := es.flatMap Outside.sons
def leaves (es : Calls) := es.flatMap (fun o=>line o.event)
def wakes (es : Calls) := es.flatMap Outside.discovered
def next (g : Nat) (es : Calls) := g+(roots es).length

private theorem splitMap (es : Calls) (f a b : Outside → List Nat)
    (h : ∀ e, f e=a e++b e) :
    (es.flatMap f).Perm (es.flatMap a ++ es.flatMap b) := by
  induction es with
  | nil => exact .nil
  | cons o es ih =>
    simp only [List.flatMap_cons,h,List.append_assoc]
    exact List.Perm.append_left _ ((List.Perm.append_left (b o) ih).trans
      (List.perm_append_comm_assoc _ _ _))

theorem bornPerm (g : Nat) (es : Calls) : (roots es).Perm (cuts (family g es)) := by
  unfold roots cuts family
  rw [List.map_flatMap,List.map_flatMap]
  apply splitMap
  intro o
  unfold Outside.create
  cases o.event <;> rfl

theorem sonsPerm (g : Nat) (es : Calls) : (sons es).Perm (below (family g es)) := by
  unfold sons below family
  rw [List.map_flatMap,List.flatMap_assoc]
  apply splitMap
  intro o
  unfold Outside.sons
  cases o.event <;> simp [children,wraps,forks,kids]

theorem leavesEq (g : Nat) (es : Calls) :
    (family g es).wraps.map Prod.snd=leaves es := by
  unfold family leaves
  rw [List.map_flatMap]
  congr 1
  funext o
  cases o.event <;> rfl

structure Caps (g : Nat) (es : Calls) : Prop where
  issued : roots es=List.range' g (roots es).length
  consumed : UniqueIn (sons es) (List.range (next g es))
  singles : leaves es ⊆ List.range g
  seen : UniqueIn (wakes es) (List.range (next g es))
  drops : es.flatMap Outside.drops=[]
  promote : es.flatMap Outside.promoted=[]

variable {g : Nat} {es : Calls}

theorem Caps.pool (h : Caps g es) : (book g es).pool=List.range (next g es) := by
  change List.range g ++ [] ++ roots es=List.range (g+(roots es).length)
  rw [List.append_nil, h.issued, List.length_range',List.range_eq_range',
    List.range_eq_range',←List.range'_append_1 (s:=0) (m:=g),Nat.zero_add]

theorem Caps.valid (h : Caps g es) (link : Chain (Gap Outside.create Outside.after) es) :
    Valid g (book g es) := by
  have all : (List.range (next g es)).Perm (nodes (family g es)) := by
    rw [←h.pool]
    change (List.range g ++ [] ++ roots es).Perm _
    rw [List.append_nil,nodes,List.append_assoc]
    exact List.Perm.append_left _ (bornPerm g es)
  have final : Forest g (family g es) := by
    refine ⟨Nat.le_of_eq List.length_range,(sonsPerm g es).nodup h.consumed.1,?_,?_⟩
    · exact fun _ z => all.mem_iff.mp (h.consumed.2 ((sonsPerm g es).mem_iff.mpr z))
    rw [leavesEq]
    exact h.singles
  have empty (ys : List Nat) : UniqueIn [] ys := ⟨.nil,List.nil_subset _⟩
  refine ⟨⟨Nat.zero_le _,.nil,List.nil_subset _,List.nil_subset _⟩,final,Nat.le_of_eq List.length_range,
    ⟨?_,fun _ z=>(bornPerm g es).mem_iff.mp z⟩,?_,?_,?_,?_,link,empty _,?_,Nat.zero_le _,
    empty _,List.nil_subset _⟩
  · change (roots es).Nodup
    rw [h.issued]
    exact List.nodup_range' _
  · change UniqueIn (es.flatMap Outside.drops) _
    rw [h.drops];exact empty _
  · rw [h.pool];exact h.consumed
  · rw [h.pool];exact h.seen
  · change UniqueIn (es.flatMap Outside.promoted) _
    rw [h.promote];exact empty _
  intro _ m; exact False.elim (List.not_mem_nil m)

#print axioms Caps.valid
end PortPulse

