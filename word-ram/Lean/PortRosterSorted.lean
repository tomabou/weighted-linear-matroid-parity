import PortRosterJoin
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A one-time linear scan *after* destructive startup compaction.
The proof keeps the compacted arrays, their bounds in 24..26,
allocator state, all endpoint positions and the chart untouched. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

namespace Merge
open PortBitmap (order)
structure Safe (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  keep : ∀ k, (k<10 ∨ 21<k) → (k<extent t u ∨ extent t u+64*u.n≤k) → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Safe.frame (h : Safe t u x y) : Frame t u x y :=
  ⟨fun k l _ m=>h.keep k l m,h.field,h.val,h.res⟩

theorem Safe.trans (a : Safe t u x y) (b : Safe t u y z) : Safe t u x z :=
  ⟨fun k l m=>(b.keep k l m).trans (a.keep k l m),b.field.trans a.field,
    b.val.trans a.val,b.res.trans a.res⟩

theorem Safe.bank (h : Safe t u x y) :
    ∀ k, queueBase t u≤k → k<positions t u → y.index k=x.index k := by
  have := bounds t u
  have := (regions t u).labels
  intro k l m;exact h.keep k (by omega) (by omega)

def Raw (t : Table) (u : Input F P) (R C : List Nat) (x : Ctrl F P) :=
  PortPeelABI.Input t (64*u.n) (directory t u.n) (queueBase t u)
    (order (64*u.n) R) (order (64*u.n) C) (tape x)

theorem orderBound (N : Nat) (R : List Nat) : (order N R).length≤N := by
  unfold PortBitmap.order
  simpa only [List.length_range] using List.length_filter_le (fun i=>decide (i∈R)) (List.range N)

theorem Safe.raw (h : Safe t u x y) (s : Raw t u R C x) : Raw t u R C y := by
  have := bounds t u
  have := orderBound (64*u.n) R
  have := orderBound (64*u.n) C
  have := (regions t u).bitmap
  refine ⟨s.low,?_,(h.frame.arg (by decide) (by decide)).trans s.first,
    (h.frame.arg (by decide) (by decide)).trans s.middle,
    (h.frame.arg (by decide) (by decide)).trans s.last,?_,?_⟩
  · change _≤y.index (header t+1)
    rw [h.keep _ (by omega) (by omega)]
    exact s.room
  · exact s.rows.copy (fun _ l m=>h.bank _ l (by omega))
  exact s.cols.copy (fun _ l m=>h.bank _ (by omega) (by omega))

structure At (t : Table) (u : Input F P) (R C : List Nat) (x y : Ctrl F P) (i : Nat) : Prop where
  safe : Safe t u x y
  keys : Keys y
  cur : y.index 15=i
  dim : y.index (header t)=64*u.n
  addr : y.index 12=extent t u+i
  row : Row t u y i R
  col : Col t u y i C
  known : ∀ j, j<i → y.index (extent t u+j)=(initial R C j).code

def start (t : Table) := prep t ;;ₚ block [.mov 10 24,.mov 14 25]
def one := combine ;;ₚ block [.save 12 19,.inc 12,.inc 15]
def cmd (t : Table) := start t ;;ₚ loop (.le (header t) 15) one

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem startRun (sc : Scalars P) (h : Layout t u x) (a : Raw t u R C x) :
    ∃ y, Runs sc u (start t) x y (45*(64*u.n)+27) ∧ At t u R C x y 0 := by
  have := bounds t u
  obtain ⟨w,p,f,k⟩ := prepRun sc h
  let y := after sc w [.mov 10 24,.mov 14 25]
  have q : Runs sc u (block [.mov 10 24,.mov 14 25]) w y 2 := straight sc u w _
  have s : Safe t u x y := by
    refine ⟨?_,f.field,f.val,f.res⟩
    intro j l _
    simp only [y,after,act,key,if_neg (show j≠10 by omega),if_neg (show j≠14 by omega),
      f.same _ l]
  have r := s.raw a
  have old : y.index 10=queueBase t u :=
    (f.same 24 (by decide)).trans a.first
  have next : y.index 14=queueBase t u+(order (64*u.n) R).length :=
    (f.same 25 (by decide)).trans a.middle
  have m : y.index 25=queueBase t u+(order (64*u.n) R).length := r.middle
  have n : y.index 26=queueBase t u+(order (64*u.n) R).length+(order (64*u.n) C).length := r.last
  have := orderBound (64*u.n) R
  have := orderBound (64*u.n) C
  have := (regions t u).bitmap
  refine ⟨y,p.seq q,s,⟨k.zero,k.one,k.two,k.three⟩,k.cursor,(s.frame.layout h).dim,k.memory,?_,?_,
    fun j hj=>False.elim (by omega)⟩
  · unfold Row
    rw [old,m]
    exact ⟨by omega,by omega,by rw [bagStart],by rw [bagStart];exact r.rows⟩
  unfold Col
  rw [next,n]
  exact ⟨by omega,by omega,by rw [bagStart],by rw [bagStart];exact r.cols⟩

theorem oneRun (sc : Scalars P) (h : At t u R C x y i) (hi : i<64*u.n) :
    ∃ z, Runs sc u one y z 24 ∧ At t u R C x z (i+1) := by
  have := bounds t u
  have := (regions t u).labels
  obtain ⟨a,p,f,row,col,w⟩ := combineRun sc h.row h.col h.cur h.keys hi
  have addr : a.index 12=extent t u+i := (f.keep 12 (by decide) (by decide) (by decide)).trans h.addr
  have pos : a.index 15=i := (f.keep 15 (by decide) (by decide) (by decide)).trans h.cur
  let b := setI a (extent t u+i) (initial R C i).code
  let c := setI b 12 (b.index 12+1)
  let z := setI c 15 (c.index 15+1)
  have save := straight sc u a [.save 12 19,.inc 12,.inc 15]
  have put : act sc a (.save 12 19)=b := by rw [act,addr,w]
  simp only [after,put] at save
  have keep (k : Nat) (l : k≠12) (m : k≠15) (e : k≠extent t u+i) : z.index k=a.index k := by
    unfold z c b
    rw [set_ne _ _ m,set_ne _ _ l,set_ne _ _ e]
  have same (k : Nat) (l : k<10 ∨ 21<k) (e : k≠extent t u+i) : z.index k=y.index k :=
    (keep k (by omega) (by omega) e).trans (f.keep k (by omega) (by omega) (by omega))
  have d : Safe t u y z :=
    ⟨fun k l e=>same k l (by omega),f.field,f.val,f.res⟩
  have small (k : Nat) (l : k≤18) (m : k≠10) (n : k≠12) (r : k≠14) (s : k≠15) :
      z.index k=y.index k :=
    (keep k n s (by omega)).trans (f.keep _ m r (by omega))
  have keys : Keys z := by
    constructor <;> rw [small _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h.keys.zero
    exact h.keys.one
    exact h.keys.two
    exact h.keys.three
  have arrays (k : Nat) (l : queueBase t u≤k) (m : k<positions t u) : z.index k=a.index k :=
    keep _ (by omega) (by omega) (by omega)
  refine ⟨z,p.seq save,h.safe.trans d,keys,?_,?_,?_,?_,?_,?_⟩
  · change c.index 15+1=_
    unfold c b
    rw [set_ne _ _ (by decide),set_ne _ _ (by omega),pos]
  · exact (same _ (by omega) (by omega)).trans h.dim
  · change b.index 12+1=_
    unfold b;rw [set_ne _ _ (by omega),addr,Nat.add_assoc]
  · unfold Row
    rw [keep 10 (by decide) (by decide) (by omega),keep 25 (by decide) (by decide) (by omega)]
    exact Tail.copy row arrays
  · unfold Col
    rw [keep 14 (by decide) (by decide) (by omega),keep 26 (by decide) (by decide) (by omega)]
    exact Tail.copy col arrays
  intro j hj
  by_cases e : j=i
  · subst j;unfold z c b
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  exact (same _ (by omega) (by omega)).trans (h.known _ (by omega))

theorem run (sc : Scalars P) (h : Layout t u x) (a : Raw t u R C x) :
    ∃ y, Runs sc u (cmd t) x y (fee (64*u.n)) ∧ Safe t u x y ∧
      Encoded t u (initial R C) y ∧ Raw t u R C y := by
  obtain ⟨v,p,k⟩ := startRun sc h a
  let I := fun i y=>At t u R C x y i
  have step (i : Nat) (hi : i<64*u.n) (y : Ctrl F P) (g : I i y) :
      ¬test y (.le (header t) 15) ∧ ∃ z, Runs sc u one y z 24 ∧ I (i+1) z :=
    ⟨by rw [test,g.dim,g.cur];omega,oneRun sc g hi⟩
  have stop (y : Ctrl F P) (g : I (64*u.n) y) : test y (.le (header t) 15) := by
    rw [test,g.dim,g.cur];omega
  obtain ⟨y,q,d⟩ := iterate I k step stop
  exact ⟨y,(p.seq q).mono (by unfold fee;omega),d.safe,d.known,d.safe.raw a⟩

#print axioms startRun
#print axioms oneRun
#print axioms run
end Merge
end PortRoster
