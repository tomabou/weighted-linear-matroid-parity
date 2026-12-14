import PortRecordStream

/-! The setup routine consumes only dimension/arena registers and
the physical compact class list. The resulting `Map` is ready for
the verified destructive sorter. -/
namespace PortRecordArena
open Lean.Grind ParityCode ParityMachine PortChart PortDeadlineModel PortDeadlineTree
open PortRecordRoute (traceAt ord)
open PortDeadlineSort (Map)
open PeelArray (Block)

def setup := bootCmd ;;ₚ stream

namespace Zone
variable {F P : Type} {g : Zone} {x y z : Ctrl F P} {i : Nat} {xs : List Nat}

structure Begin (g : Zone) (x : Ctrl F P) (xs : List Nat) : Prop extends g.Prepared x where
  first : x.index 88=g.Q
  lastKey : x.index 89=g.endKey
  initial : x.index 90=0
  low : 100≤x.index 92
  high : x.index 93≤g.R
  length : x.index 92+xs.length=x.index 93
  block : Block x.index (x.index 92) xs
  ordered : xs.Pairwise (· < ·)
  small : ∀ i∈xs, i<g.size

structure Safe (g : Zone) (x y : Ctrl F P) : Prop where
  low : ∀ i, i<60 → y.index i=x.index i
  output : y.index 85=x.index 85
  mem : ∀ i, 100≤i → i<g.R ∨ g.endKey≤i → y.index i=x.index i
  prices : ∀ i, i<g.Q ∨ g.endKey≤i → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result

theorem Begin.cursor (b : g.Begin x xs) (e : g.Cold x y) : g.Cursor y xs 0 := by
  have lo := b.low
  have hi := b.high
  have len := b.length
  have same : y.index 92=x.index 92 := e.work _ (by decide) (by decide)
  have stop : y.index 93=x.index 93 := e.work _ (by decide) (by decide)
  refine ⟨(e.work _ (by decide) (by decide)).trans b.first,
    (e.work _ (by decide) (by decide)).trans b.lastKey,
    (e.work _ (by decide) (by decide)).trans b.initial,
    xs,by omega,by omega,by omega,?_,b.ordered,fun j => ⟨fun m => ⟨Nat.zero_le _,m⟩, fun h => h.2⟩⟩
  rw [same]
  exact b.block.copy (fun _ _ _ => e.mem _ (by omega) (by omega))

theorem Cold.safe (b : g.Cold x y) (s : g.Separated) (m : g.Guard y z) : g.Safe x z := by
  obtain ⟨_,_,_,_⟩ := s.levels
  exact ⟨fun i l => (m.keep _ (by omega) (by omega)).trans (b.low i l),
    (m.keep 85 (by omega) (by omega)).trans b.output,fun i lo q => (m.keep _ (by omega) (by omega)).trans (b.mem i lo q),
    fun i q => (congrFun m.val i).trans (b.prices i q),
    m.field.trans b.field,m.result.trans b.result⟩

theorem Safe.record (m : g.Safe x y) (s : g.Separated) (hi : i<g.size) :
    y.index (g.ptr i)=x.index (g.ptr i) ∧ y.index (g.ptr i+1)=x.index (g.ptr i+1) ∧
      PortDeadlineMerge.key y (g.ptr i)=PortDeadlineMerge.key x (g.ptr i) := by
  obtain ⟨lo,hi⟩ := s.ptrBounds hi
  obtain ⟨_,_,_,_⟩ := s.levels
  refine ⟨m.mem _ lo (by omega),m.mem _ (by omega) (by omega),?_⟩
  unfold PortDeadlineMerge.key
  rw [m.prices _ (by omega),m.prices _ (by omega)]

def setupFee (g : Zone) := g.bootFee+g.streamFee

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P}

omit [Field F] [DecidableEq F] [IntModule P] [Std.IsLinearOrder P] in
theorem Progress.atLeaf (b : g.Progress x xs g.size) (w : Route g.depth) :
    (g.heap.state x).at w = if ord w∈xs then
      some (PortDeadlineMerge.key x (g.id (ord w)),g.id (ord w)) else none := by
  have sm : ord w < g.size := PortRecordRoute.small w
  have q := (b.sep.keyBounds sm).2.2
  rw [b.occupied]
  by_cases a : ord w∈xs
  · rw [ite_eq_left ⟨sm,a⟩,ite_eq_left a,cand,ite_eq_right (by omega)]
  rw [ite_eq_right (by exact fun m => a m.2),ite_eq_right a]

omit [Field F] [DecidableEq F] [IntModule P] [Std.IsLinearOrder P] in
theorem Progress.map (b : g.Progress x xs g.size) : Map g.heap g.D g.endKey x := by
  obtain ⟨_,_,_,_⟩ := b.sep.levels
  refine ⟨g.valid,?_,by omega,fun i m => (b.sep.bounds i m).2.2,
    b.out,by omega,b.tree,?_⟩
  · rw [b.root,heap,PortDeadlineHeap.root]; rfl
  intro w v h
  rw [b.atLeaf w] at h
  split at h
  · cases h
    obtain ⟨l,r,_⟩ := b.sep.keyBounds (PortRecordRoute.small w)
    have k := b.toResident.record w
    obtain ⟨links,same⟩ := b.toResident.chain w
    have space := b.sep.descriptors
    have sealedAt := PortRecordRoute.sealed g.D g.R g.endKey (d:=g.d) (by change g.keys≤_;omega) w
    refine ⟨l,r,k.1,_,?_,?_,same⟩
    · rw [show x.index (_+1)=_ from k.2.1];exact links
    rw [show x.index (_+1)=_ from k.2.1];exact sealedAt
  contradiction

theorem make (b : g.Begin x xs) :
    ∃ z, Runs sc u setup x z g.setupFee ∧ g.Safe x z ∧
      g.Progress z xs g.size ∧ Map g.heap g.D g.endKey z := by
  obtain ⟨y,r,e,a⟩ := boot (sc:=sc) (u:=u) b.toPrepared
  obtain ⟨z,t,f,s⟩ := run (sc:=sc) (u:=u) a (b.cursor e)
  exact ⟨z,r.seq t,e.safe b.sep f,s,s.map⟩

#print axioms Begin.cursor
#print axioms Cold.safe
#print axioms Safe.record
#print axioms Progress.atLeaf
#print axioms Progress.map
#print axioms make

end Zone
end PortRecordArena
