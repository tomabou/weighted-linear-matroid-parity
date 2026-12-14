import PortRecordGroups

/-! Read each endpoint record directly from the original loaded tape.
A relocation and a full class sweep can intervene before this read.
The physical inverse pointer is retained for store dispatch. -/
namespace PortRecordStart
open Lean.Grind ParityCode PortChart
open PortLaunch.Records (base ptr Item)
open PortRoster (Loaded)
open PortRecordBank (point)
open TensorBlocks (Table)
open FiveScan (Task)
open ParityPrice (Lex)

variable {F P : Type} {x y z w : Ctrl F P} {t : Table}
  {p R : Nat} {v : Task Nat Nat (Lex P) F}

structure Payload (z : Ctrl F P) (p R : Nat) (v : Task Nat Nat (Lex P) F) : Prop where
  small : ∀ i∈v.xs, 100≤ptr p i ∧ ptr p i+1<R
  read : ∀ i∈v.xs, Item z (ptr p i) (v.g.block i) i (v.g.h i)

theorem Payload.next (h : Payload z p R v) (g : PortRecordBank.Fixed R z w) :
    Payload w p R v := by
  refine ⟨h.small,fun i m => ?_⟩
  obtain ⟨a,b⟩ := h.small i m
  unfold Item
  rw [g.keep _ (by omega),g.keep _ (by omega),g.vals _ (by omega),g.vals _ (by omega)]
  exact h.read i m

theorem Payload.block (h : Payload z p R v) :
    ∀ i∈v.xs, z.index (point p i)=v.g.block i+1 :=
  fun _ m => (h.read _ m).1

theorem Payload.height (h : Payload z p R v) :
    ∀ i∈v.xs, PortDeadlineMerge.key z (point p i)=v.g.h i :=
  fun _ m => (h.read _ m).2.2

theorem Payload.lifted (h : Payload z p R v) {i : Nat} (m : i∈(PortScanLift.task p v).xs) :
    100≤i ∧ i+1<R ∧ z.index i=(PortScanLift.task p v).g.block i+1 ∧
    z.index (i+1)=PortScanLift.raw p i ∧ PortDeadlineMerge.key z i=(PortScanLift.task p v).g.h i := by
  obtain ⟨j,u,rfl⟩ := List.mem_map.mp m
  simp only [PortScanLift.task,Function.comp_apply,PortScanLift.name]
  exact ⟨(h.small _ u).1,(h.small _ u).2,h.read _ u⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {L : Labels}

theorem payload (h : Loaded t D L x) (b : Reload t D x y) (q : PreFrame t D.u y z) :
    Payload z (base t D) (y.index 97) h.toSorted.sample.shot.task := by
  have read (i) (m : i∈h.toSorted.sample.shot.task.xs) :=
    h.toIndexed.read (i:=i) (h.toSorted.sample.perm.subset m)
  have room := b.arena
  rw [b.basePtr] at room
  refine ⟨fun i m => ⟨(read i m).1,Nat.lt_of_lt_of_le (read i m).2.1 room⟩,fun i m => ?_⟩
  obtain ⟨lo,hi,a,c,d⟩ := read i m
  have up : base t D≤extent t D.u := by unfold base extent positions Job.N;omega
  have low : queueBase t D.u≤ptr (base t D) i := by unfold ptr base;omega
  have after : roles t D.u+4*D.u.n≤ptr (base t D) i := by unfold roles ptr base Job.N;omega
  have keep (j) (e : j=ptr (base t D) i ∨ j=ptr (base t D) i+1) :
      z.index j=x.index j :=
    (q.keep j (by omega) (by omega)).trans (b.words _ (by omega) (by omega))
  unfold Item
  rw [keep _ (.inl rfl),keep _ (.inr rfl),q.vals,b.vals]
  exact ⟨a,c,d⟩

#print axioms Payload.next
#print axioms Payload.block
#print axioms Payload.height
#print axioms Payload.lifted
#print axioms payload

end PortRecordStart
