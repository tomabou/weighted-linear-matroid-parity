import PortRecordKey

/-! One constant-cost publication to the contiguous deadline record bank.
The cursor advances by three words in that bank, two in the immutable
endpoint bank and one in the complete heap's leaf layer. -/
namespace PortRecordStride
open Lean.Grind ParityCode ParityMachine PortChart
open PortRecordKey (Transfer)
open PortDeadlineMerge

variable {F P : Type} {x y z : Ctrl F P} {p q l h i j : Nat}

def addr (q i : Nat) := q+3*i
def endpoint (p i : Nat) := p+2*i
def last (h i : Nat) := h+4*(i/2)

def Fixed (x y : Ctrl F P) (q i : Nat) : Prop :=
  (∀ k, (k<70 ∨ 74≤k) → k≠79 → k≠80 → k<q ∨ addr q i ≤ k → y.index k=x.index k) ∧
  (∀ k, k<q ∨ addr q i ≤ k → y.value k=x.value k) ∧
  y.field=x.field ∧ y.result=x.result

structure Stamp (x y : Ctrl F P) (p q l h i : Nat) : Prop where
  slot : y.index (addr q i)=l+i
  tree : y.index (addr q i+1)=last h i
  item : y.index (addr q i+2)=endpoint p i
  price : PortDeadlineMerge.key y (addr q i)=PortDeadlineMerge.key x (endpoint p i)

structure Prefix (x y : Ctrl F P) (p q l h i j : Nat) : Prop where
  fixed : Fixed x y q i
  done : ∀ k, k<i → Stamp x y p q l h k
  low : 100≤p
  qAt : y.index 70=addr q i
  lAt : y.index 71=l+i
  hAt : y.index 72=h+4*j
  pAt : y.index 73=endpoint p i

def bump : List Atom := [.inc 70,.inc 70,.inc 70,.inc 71,.inc 73,.inc 73]
def single := PortRecordKey.cmd ;;ₚ block bump

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

omit [DecidableEq F] [DecidableLE P] in
theorem progress (sc : Scalars P) (x : Ctrl F P) :
    let z := after sc x bump
    z.index 70=x.index 70+3 ∧ z.index 71=x.index 71+1 ∧ z.index 73=x.index 73+2 ∧
    (∀ k, k≠70 → k≠71 → k≠73 → z.index k=x.index k) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro k a b c
  simp only [bump,after,act,setI,put,ite_eq_right a,ite_eq_right b,ite_eq_right c]

set_option maxHeartbeats 1600000

theorem step (v : Prefix x y p q l h i j) (eq : i/2=j) (room : endpoint p i+1<q) :
    ∃ z, Runs sc u single y z 19 ∧ Prefix x z p q l h (i+1) j := by
  have lo := v.low
  unfold endpoint at room
  obtain ⟨w,r,e⟩ := PortRecordKey.transfer (sc:=sc) (u:=u) v.qAt v.pAt
    (by unfold endpoint;omega) (by unfold endpoint addr;omega)
  obtain ⟨a,b,c,f⟩ := progress sc w
  let z := after sc w bump
  have same (k : Nat) (u : k<70 ∨ 74≤k) (a : k≠79) (b : k≠80)
      (out : k<addr q i ∨ addr q (i+1)≤k) : z.index k=y.index k := by
    unfold addr at out
    exact (f _ (by omega) (by omega) (by omega)).trans
      (e.indexFrame _ (by unfold addr;omega) (by unfold addr;omega)
        (by unfold addr;omega) a b)
  have val (k : Nat) (out : k<addr q i ∨ addr q (i+1)≤k) : z.value k=y.value k := by
    unfold addr at out
    exact e.valFrame _ (by unfold addr;omega) (by unfold addr;omega)
  have reg (k : Nat) (small : k<74) : w.index k=y.index k :=
    e.indexFrame _ (by unfold addr;omega) (by unfold addr;omega)
      (by unfold addr;omega) (by omega) (by omega)
  refine ⟨z,r.seq (straight sc u w bump),⟨?_,?_,lo,?_,?_,?_,?_⟩⟩
  · exact ⟨fun k xk n m out => (same k xk n m (by unfold addr at *;omega)).trans
      (v.fixed.1 _ xk n m (by unfold addr at *;omega)),
      fun k out => (val k (by unfold addr at *;omega)).trans
      (v.fixed.2.1 _ (by unfold addr at *;omega)),
      e.field.trans v.fixed.2.2.1,e.result.trans v.fixed.2.2.2⟩
  · intro k lt
    by_cases g : k=i
    · subst k
      refine ⟨?_,?_,?_,?_⟩
      · exact (f _ (by unfold addr;omega) (by unfold addr;omega) (by unfold addr;omega)).trans
          (e.leaf.trans v.lAt)
      · rw [last,eq]
        exact (f _ (by unfold addr;omega) (by unfold addr;omega) (by unfold addr;omega)).trans
          (e.parent.trans v.hAt)
      · exact (f _ (by unfold addr;omega) (by unfold addr;omega) (by unfold addr;omega)).trans
          e.payload
      · have read : PortDeadlineMerge.key y (endpoint p i) =
            PortDeadlineMerge.key x (endpoint p i) := by
          unfold PortDeadlineMerge.key
          rw [v.fixed.2.1 _ (by unfold endpoint addr;omega),
            v.fixed.2.1 _ (by unfold endpoint addr;omega)]
        exact e.price.trans read
    have old := v.done k (by omega)
    have hold (n : Nat) (lb : addr q k≤n) (ub : n≤addr q k+2) : z.index n=y.index n := by
      unfold addr at lb ub
      exact same _ (by omega) (by omega) (by omega) (by unfold addr;omega)
    refine ⟨(hold _ (by omega) (by omega)).trans old.slot,
      (hold _ (by omega) (by omega)).trans old.tree,
      (hold _ (by omega) (by omega)).trans old.item,?_⟩
    rw [←old.price]
    unfold PortDeadlineMerge.key
    rw [val _ (by unfold addr;omega),val _ (by unfold addr;omega)]
  · change z.index 70 = _
    exact a.trans (by rw [reg 70 (by decide),v.qAt];unfold addr;omega)
  · exact b.trans (by rw [reg 71 (by decide),v.lAt];omega)
  · exact (f _ (by decide) (by decide) (by decide)).trans ((reg 72 (by decide)).trans v.hAt)
  exact c.trans (by rw [reg 73 (by decide),v.pAt];unfold endpoint;omega)

#print axioms progress
#print axioms step

end PortRecordStride
