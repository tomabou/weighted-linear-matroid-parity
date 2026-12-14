import PortRecordRoute

/-! The sorting machine keeps four disjoint regions: paired endpoint
records, mutable winners, four-word upward descriptors and three-word
keys. Output follows the entire key bank. A leaf witness names an
actual endpoint pointer and a real, sealed, upward path. -/
namespace PortRecordArena
open Lean.Grind PortDeadlineTree PortDeadlineHeap PortDeadlineModel
open ParityCode
open PortRecordRoute (ord traceAt)
open PortDeadlineWalk (words)
open PortDeadlineMerge (key)
open PortRecordStride (Stamp endpoint Fixed)

structure Zone where
  p : Nat
  R : Nat
  D : Nat
  Q : Nat
  d : Nat

namespace Zone
variable (g : Zone)
def depth := g.d+1
def size := 2^g.depth
def extent := 2^(g.depth+1)-1
def leaf := PortRecordRoute.leaf g.R g.d
def desc := PortRecordRoute.parent g.D g.d
def keys := PortRecordRoute.keysAfter g.D g.d
def endKey := PortRecordStride.addr g.Q g.size
def id (i : Nat) := PortRecordStride.addr g.Q i
def ptr (i : Nat) := endpoint g.p i
def heap := layout g.R g.depth 1

structure Separated : Prop where
  low : 100≤g.p
  payload : g.p+2*g.size≤g.R
  winners : g.R+g.extent≤g.D
  descriptors : g.keys≤g.Q

variable {g} {F P : Type} {x y : Ctrl F P} {i : Nat}

theorem Separated.levels (v : g.Separated) :
    100≤g.R ∧ g.R≤g.D ∧ g.D≤g.Q ∧ g.Q≤g.endKey := by
  have a := v.low
  have b := v.payload
  have c := v.winners
  have d := v.descriptors
  unfold keys PortRecordRoute.keysAfter at d
  unfold endKey PortRecordStride.addr
  omega

theorem Separated.bounds (v : g.Separated) (i : Nat) (m : i ∈ g.heap.cells) :
    g.R ≤ i ∧ i < g.R+g.extent ∧ 100≤i ∧ i<g.D := by
  have h := layout_bounds v.levels.1 v.winners i m
  obtain ⟨a,b,lt,_,up,_,e⟩ := PortDeadlineHeap.label g.R g.depth 1 i (by decide) m
  have top : 2*2^a≤2^(g.depth+1) := by
    rw [←Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change b<2*2^a at up
  unfold extent
  exact ⟨by omega,by omega,h⟩

theorem Separated.keyBounds (v : g.Separated) (hi : i<g.size) :
    g.D≤g.id i ∧ g.id i + 2 < g.endKey ∧ 100≤g.id i := by
  obtain ⟨a,b,c,_⟩ := v.levels
  unfold id endKey PortRecordStride.addr
  omega

theorem Separated.ptrBounds (v : g.Separated) (hi : i<g.size) :
    100≤g.ptr i ∧ g.ptr i+1<g.R := by
  have := v.low
  have := v.payload
  unfold ptr endpoint
  omega

theorem valid (g : Zone) : g.heap.Valid := layout_valid g.R g.depth 1 0 (by decide) (by decide)

structure Resident (g : Zone) (x : Ctrl F P) : Prop where
  sep : g.Separated
  root : x.index 83 = g.R
  out : g.endKey ≤ x.index 85
  jobs : ∀ j<g.size-1, words x (g.D+4*j)=PortDeadlineTable.job g.D g.R j
  links : ∀ i<g.size, Stamp x x g.p g.Q g.leaf g.desc i

structure Guard (g : Zone) (x y : Ctrl F P) : Prop where
  keep : ∀ k, (k<70 ∨ 82<k ∧ k<86 ∨ 93<k) → k<g.R ∨ g.D≤k → y.index k=x.index k
  val : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem Guard.same (g : Zone) (x : Ctrl F P) : g.Guard x x :=
  ⟨fun _ _ _ => rfl,rfl,rfl,rfl⟩

theorem Guard.thenDo {z : Ctrl F P} (a : g.Guard x y) (b : g.Guard y z) : g.Guard x z :=
  ⟨fun _ p q => (b.keep _ p q).trans (a.keep _ p q),b.val.trans a.val,
    b.field.trans a.field,b.result.trans a.result⟩

theorem Guard.resident (a : g.Guard x y) (r : g.Resident x) : g.Resident y := by
  obtain ⟨lo,up,_,_⟩ := r.sep.levels
  refine ⟨r.sep,(a.keep _ (by omega) (by omega)).trans r.root,
    Nat.le_trans r.out (Nat.le_of_eq (a.keep _ (by omega) (by omega)).symm),?_,?_⟩
  · intro j h
    have e := r.jobs j h
    unfold words at e ⊢
    rw [a.keep _ (by omega) (by omega),a.keep _ (by omega) (by omega),
      a.keep _ (by omega) (by omega),a.keep _ (by omega) (by omega)]
    exact e
  intro j h
  obtain ⟨z,_,hh⟩ := r.sep.keyBounds h
  unfold id at z hh
  have e := r.links j h
  refine ⟨(a.keep _ (by omega) (by omega)).trans e.slot,
    (a.keep _ (by omega) (by omega)).trans e.tree,(a.keep _ (by omega) (by omega)).trans e.item,?_⟩
  unfold key
  rw [a.val]
  exact e.price

theorem Resident.record (r : g.Resident x) (w : Route g.depth) :
    let k := g.id (ord w)
    x.index k=g.heap.slot w ∧ x.index (k+1)=head g.D 1 w ∧ x.index (k+2)=g.ptr (ord w) ∧
    key x k=key x (g.ptr (ord w)) := by
  have s := r.links (ord w) (PortRecordRoute.small w)
  exact ⟨s.slot.trans (PortRecordRoute.slot _ w).symm,
    s.tree.trans (PortRecordRoute.first _ w).symm,s.item,s.price⟩

theorem Resident.chain (r : g.Resident x) (w : Route g.depth) :
    PortDeadlineWalk.Chain x g.D (head g.D 1 w) (spine g.D g.R 1 w) ∧
    (spine g.D g.R 1 w).map PortDeadlineModel.Job.model=g.heap.jobs w := by
  have b := r.sep.winners
  have c : g.R+(2^g.depth-1)≤g.D := by unfold extent at b;rw [Nat.pow_succ] at b;omega
  exact PortDeadlineHeap.resident r.sep.levels.1 c r.jobs w

#print axioms Separated.levels
#print axioms Separated.bounds
#print axioms Separated.keyBounds
#print axioms Separated.ptrBounds
#print axioms valid
#print axioms Guard.same
#print axioms Guard.thenDo
#print axioms Guard.resident
#print axioms Resident.record
#print axioms Resident.chain

end Zone
end PortRecordArena
