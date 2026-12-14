import PortRecordBoot

/-! Insertion consumes the current key, not a label supplied by the
verifier. Its leaf and ancestor addresses are read from that key.
The complete physical update, including every ancestor, leaves the
endpoint bank and the unprocessed label stream intact. -/
namespace PortRecordArena
open Lean.Grind PortDeadlineTree PortDeadlineModel PortDeadlineHeap
open ParityCode ParityMachine PortChart
open PortRecordRoute (ord traceAt)
open PortDeadlineMerge (cell)

def load : List Atom := [.mov 71 88,.get 72 88,.mov 70 88,.inc 70,.get 70 70,.inc 92]
def insert := block load ;;ₚ PortDeadlineUpdate.program

namespace Zone
variable {F P : Type} {x y z : Ctrl F P} {g : Zone} {i : Nat}
structure Visit (g : Zone) (x y : Ctrl F P) (n : Nat) : Prop extends g.Guard x y where
  ptr : y.index 88=x.index 88
  endPtr : y.index 89=x.index 89
  axis : y.index 90=x.index 90
  read : y.index 92=x.index 92+n
  stop : y.index 93=x.index 93

theorem Visit.refl (x : Ctrl F P) (g : Zone) : g.Visit x x 0 :=
  ⟨.same _ _,rfl,rfl,rfl,rfl,rfl⟩

theorem Visit.thenDo {m n : Nat} (a : g.Visit x y m) (b : g.Visit y z n) :
    g.Visit x z (m+n) :=
  ⟨a.toGuard.thenDo b.toGuard,b.ptr.trans a.ptr,b.endPtr.trans a.endPtr,b.axis.trans a.axis,
    by rw [b.read,a.read,Nat.add_assoc],b.stop.trans a.stop⟩

theorem scratch [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] (r : g.Resident x) (k : Nat) (hk : 70≤k) (small : k≤93)
    (ok : k≤82 ∨ 86≤k) (v : Nat) :
    g.Guard x (setI x k v) ∧ g.heap.state (setI x k v)=g.heap.state x := by
  refine ⟨⟨fun _ a _ => set_ne _ _ (by omega),rfl,rfl,rfl⟩,?_⟩
  apply HeapLayout.state_same
  intro i m
  have := (r.sep.bounds _ m).2.2.1
  unfold cell
  rw [set_ne _ _ (by omega)]
  rfl

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

omit [DecidableEq F] [DecidableLE P] in
theorem loadOk (sc : Scalars P) (x : Ctrl F P) (hi : 100≤x.index 88) :
    let z := after sc x load
    z.index 71=x.index 88 ∧ z.index 72=x.index (x.index 88) ∧
    z.index 70=x.index (x.index 88+1) ∧ z.index 92=x.index 92+1 ∧
    (∀ k, k≠70 → k≠71 → k≠72 → k≠92 → z.index k=x.index k) := by
  have lo : x.index 88≠71 := by omega
  have lo' : x.index 88+1≠70 := by omega
  have lo'' : x.index 88+1≠71 := by omega
  have lo''' : x.index 88+1≠72 := by omega
  refine ⟨rfl,?_,?_,rfl,?_⟩
  · simp [load,after,act,setI,put,lo]
  · simp [load,after,act,setI,put,lo',lo'',lo''']
  intro k a b c d
  simp only [load,after,act,setI,put,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]

variable [Std.IsLinearOrder P]

set_option maxHeartbeats 1400000

theorem install (r : g.Resident x) (hi : i<g.size) (q : x.index 88=g.id i) :
    ∃ z, Runs sc u insert x z (28*g.depth+10) ∧ g.Visit x z 1 ∧
      g.heap.state z=((g.heap.state x).set (traceAt g.depth i) (cand x (g.id i))).1 := by
  let a := after sc x load
  let w := traceAt g.depth i
  have ordEq : ord w = i := PortRecordRoute.index hi
  have hiQ := (r.sep.keyBounds hi).2.2
  obtain ⟨qAt,leaf,parent,read,reg⟩ := loadOk sc x (by rw [q];exact hiQ)
  have leafAddr : a.index 72=g.heap.slot w := by
    rw [show a.index 72=x.index (x.index 88) from leaf,q,←ordEq]
    exact (r.record w).1
  have path : a.index 70=head g.D 1 w := by
    rw [show a.index 70=x.index (x.index 88+1) from parent,q,←ordEq]
    exact (r.record w).2.1
  have v : g.Visit x a 1 :=
    ⟨⟨fun _ h _ => reg _ (by omega) (by omega) (by omega) (by omega),rfl,rfl,rfl⟩,
     rfl,rfl,rfl,read,rfl⟩
  have coeff : g.heap.state a = g.heap.state x := by
    apply HeapLayout.state_same
    intro j mj
    have := (r.sep.bounds _ mj).2.2.1
    unfold cell
    rw [show a.index j=x.index j from reg _ (by omega) (by omega) (by omega) (by omega)]
    rfl
  obtain ⟨jobs,exactJ⟩ := (v.toGuard.resident r).chain w
  rw [←path] at jobs
  obtain ⟨a0,a1,_,_⟩ := r.sep.levels
  have room : a.index 72<g.D := by rw [leafAddr];exact (r.sep.bounds _ (g.heap.slot_mem w)).2.2.2
  obtain ⟨z,t,eq,val,field,res,keep,low⟩ := physicalOutside (sc:=sc) (u:=u) g.heap w
    g.valid (fun _ m => (r.sep.bounds _ m).2.2.1) leafAddr room (by omega) jobs exactJ
  have extra (k : Nat) (l : 82<k) (h : k<100) : z.index k=a.index k :=
    keep k l (fun m => Nat.not_le.mpr h (r.sep.bounds _ m).2.2.1)
  have stay : g.Visit a z 0 := by
    refine ⟨⟨?_,val,field,res⟩,extra _ (by decide) (by decide),extra _ (by decide) (by decide),
      extra _ (by decide) (by decide),extra _ (by decide) (by decide),extra _ (by decide) (by decide)⟩
    intro k stable outside
    by_cases c : k<70
    · exact low _ (by omega)
    apply keep _ (by omega)
    intro m
    obtain ⟨_,_,_,_⟩ := r.sep.bounds _ m
    omega
  refine ⟨z,((straight sc u x load).seq t).mono (by change 6+_≤_;omega),v.thenDo stay,?_⟩
  rw [eq,coeff,show a.index 71=g.id i from qAt.trans q]
  rfl
#print axioms Visit.refl
#print axioms Visit.thenDo
#print axioms scratch
#print axioms loadOk
#print axioms install

end Zone
end PortRecordArena
