import PortRecordArena

/-! Allocation preconditions name only scalar pointers and bounds:
there need not be any preexisting upward link, key, leaf or cache
entry in the heap. Boot computes every one of these arrays. -/
namespace PortRecordArena
open Lean.Grind PortDeadlineModel PortDeadlineTree PortDeadlineMerge
open ParityCode PortChart
open PortDeadlineWalk (words)
open PortRecordStride (Stamp endpoint Fixed)
open ParityPrice (Lex)

theorem emptyState {F P : Type} {d : Nat} (l : HeapLayout d) (x : Ctrl F P)
    (zero : ∀ i∈l.cells, x.index i=0) : l.state x=Tree.empty (Lex P) d := by
  induction l with
  | leaf i =>
    have z := zero i List.mem_cons_self
    rw [HeapLayout.state,PortDeadlineMerge.cell,z];rfl
  | fork i l r il ir =>
    have z := zero i List.mem_cons_self
    have hl := il (fun j h => zero j (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    have hr := ir (fun j h => zero j (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    rw [HeapLayout.state,hl,hr,PortDeadlineMerge.cell,z];rfl

def bootCmd := PortDeadlineTable.program ;;ₚ PortRecordStride.batch ;;ₚ PortDeadlineClear.program

#print axioms emptyState

namespace Zone
variable {F P : Type} {g : Zone} {x y z : Ctrl F P}

def bootFee (g : Zone) := (40*(2^g.d-1)+19)+((44*2^g.d+1)+(4*g.extent+1))

structure Prepared (g : Zone) (x : Ctrl F P) : Prop where
  sep : g.Separated
  table : PortDeadlineTable.Ready x g.D g.R (2^g.d-1)
  base : x.index 73=g.p
  key : x.index 70=g.Q
  leaf : x.index 71=g.leaf
  desc : x.index 72=g.desc
  last : x.index 74=g.endKey
  root : x.index 83=g.R
  zero : x.index 84=0
  out : g.endKey≤x.index 85
  start : x.index 86=g.R
  stop : x.index 87=g.R+g.extent

structure Cold (g : Zone) (x y : Ctrl F P) : Prop where
  mem : ∀ i, 100≤i → i<g.R ∨ g.endKey≤i → y.index i=x.index i
  low : ∀ i, i<60 → y.index i=x.index i
  output : y.index 85=x.index 85
  work : ∀ i, 87<i → i<100 → y.index i=x.index i
  prices : ∀ i, i<g.Q ∨ g.endKey≤i → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result

structure Blank (g : Zone) (y : Ctrl F P) : Prop extends g.Resident y where
  initial : g.heap.state y = Tree.empty (Lex P) g.depth

theorem half (g : Zone) : g.size=2*2^g.d := by rw [size,depth,Nat.pow_succ']

theorem parents (g : Zone) : g.size-1=2*(2^g.d-1)+1 := by
  have := Nat.pow_pos (by decide : 0<2) (n:=g.d)
  rw [half];omega

theorem finishAddr (g : Zone) : g.keys=g.D+4+8*(2^g.d-1) := by
  unfold keys PortRecordRoute.keysAfter
  rw [Nat.pow_succ]
  have h : 0<2^g.d := Nat.pow_pos (by decide)
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

set_option maxHeartbeats 1700000

theorem boot (a : g.Prepared x) :
    ∃ y, Runs sc u bootCmd x y g.bootFee ∧ g.Cold x y ∧ g.Blank y := by
  obtain ⟨lo,up,klo,khi⟩ := a.sep.levels
  obtain ⟨v,r,jobs,vkeep,vval,vfield,vres,reg,stable⟩ :=
    PortDeadlineTable.runComplete (sc:=sc) (u:=u) a.table (by omega)
  have room := a.sep.payload
  have step : PortRecordStride.Ready v g.p g.Q g.leaf g.desc (2^g.d) := by
    refine ⟨(reg _ (by decide) (by decide)).trans a.base,
      (reg _ (by decide) (by decide)).trans a.key,(reg _ (by decide) (by decide)).trans a.leaf,
      (reg _ (by decide) (by decide)).trans a.desc,?_,a.sep.low,?_⟩
    · rw [reg _ (by decide) (by decide),a.last,endKey,half]
    rw [half] at room;omega
  obtain ⟨w,s,b⟩ := PortRecordStride.run (sc:=sc) (u:=u) step
  rw [←half] at b
  have work (i : Nat) (li : 82<i) (hi : i<100) : w.index i=x.index i :=
    (b.fixed.1 i (by omega) (by omega) (by omega) (by omega)).trans (reg i (by omega) hi)
  have start : w.index 86=g.R := (work _ (by decide) (by decide)).trans a.start
  have stop : w.index 87=g.R+g.extent := (work _ (by decide) (by decide)).trans a.stop
  obtain ⟨y,t,e⟩ := PortDeadlineClear.run (sc:=sc) (u:=u) (n:=g.extent)
    (by rw [start];omega) ((work _ (by decide) (by decide)).trans a.zero)
    (by rw [stop,start])
  have lim := a.sep.winners
  have keep (i : Nat) (h : i≠86) (away : i<g.R ∨ g.R+g.extent≤i) :
      y.index i=w.index i := by
    rw [e.protect i h,start,stop,ite_eq_right (by omega)]
  have untouched (i : Nat) (li : 82<i) (hi : i<100) (ne : i≠86) : y.index i=x.index i :=
    (keep i ne (by omega)).trans (work i li hi)
  have beyond := a.sep.descriptors
  have prices (i : Nat) (free : i<g.Q ∨ g.endKey≤i) : y.value i=x.value i :=
    (congrFun e.value i).trans ((b.fixed.2.1 _ free).trans (congrFun vval _))
  have oldLow (i : Nat) (li : i<60) : y.index i=x.index i :=
    (keep i (by omega) (by omega)).trans
      ((b.fixed.1 i (by omega) (by omega) (by omega) (by omega)).trans (stable i li))
  refine ⟨y,r.seq (s.seq t),⟨?_,oldLow,untouched _ (by decide) (by decide) (by decide),fun i l h => untouched i (by omega) h (by omega),prices,
    e.field.trans (b.fixed.2.2.1.trans vfield),e.result.trans (b.fixed.2.2.2.trans vres)⟩,
    ⟨a.sep,(untouched _ (by decide) (by decide) (by decide)).trans a.root,
      Nat.le_trans a.out (Nat.le_of_eq (untouched _ (by decide) (by decide) (by decide)).symm),
      ?_,?_⟩,?_⟩
  · intro i li out
    refine (keep i (by omega) (by omega)).trans
      ((b.fixed.1 i (by omega) (by omega) (by omega) (by unfold endKey at out;omega)).trans
        (vkeep i li ?_))
    rw [←finishAddr]
    omega
  · intro j hj
    rw [←parents] at jobs
    have eq := jobs j hj
    have q : g.keys=g.D+4*(g.size-1) := rfl
    have fixed (i : Nat) (l : g.D≤i) (h : i<g.keys) : y.index i=v.index i :=
      (keep i (by omega) (by omega)).trans
        (b.fixed.1 _ (by omega) (by omega) (by omega) (by omega))
    unfold words at eq ⊢
    rw [fixed _ (by omega) (by omega),fixed _ (by omega) (by omega),
      fixed _ (by omega) (by omega),fixed _ (by omega) (by omega)]
    exact eq
  · intro i hi
    obtain ⟨lower,_,_⟩ := a.sep.keyBounds hi
    obtain ⟨_,below⟩ := a.sep.ptrBounds hi
    unfold id at lower
    unfold ptr at below
    have mark := b.done i hi
    refine ⟨(keep _ (by omega) (by omega)).trans mark.slot,
      (keep _ (by omega) (by omega)).trans mark.tree,(keep _ (by omega) (by omega)).trans mark.item,?_⟩
    have ep : PortDeadlineMerge.key y (endpoint g.p i)=PortDeadlineMerge.key v (endpoint g.p i) := by
      unfold PortDeadlineMerge.key
      rw [prices _ (by omega),prices _ (by omega),vval]
    rw [ep]
    unfold PortDeadlineMerge.key
    rw [e.value]
    exact mark.price
  apply emptyState
  intro i mi
  obtain ⟨i0,i1,i2,_⟩ := a.sep.bounds _ mi
  rw [e.protect i (by omega),start,stop,ite_eq_left (by omega)]
#print axioms half
#print axioms parents
#print axioms finishAddr
#print axioms boot

end Zone
end PortRecordArena
