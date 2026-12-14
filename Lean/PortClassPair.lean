import PortClassPass
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Two passes for one role. Pointer words d+1 and d+2 are equal
because the two sides are contiguous, including either empty side. -/
namespace PortClass
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster Slot)
open PeelArray (Block)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P}
    {M B Q T i j k A p q l d : Nat} {r : Roster} {g : Nat→Nat}
    {plus row : Bool} {L : List Nat}

def first (d : Nat) (plus : Bool) : List Atom := [.mov 14 d,.lit 16 (role plus)]
def middle (d : Nat) : List Atom := [.mov (d+1) 14,.mov (d+2) 14]
def last (d : Nat) : List Atom := [.mov (d+3) 14]

def pair (d : Nat) (plus : Bool) :=
  block (first d plus) ;;ₚ pass true ;;ₚ block (middle d) ;;ₚ pass false ;;ₚ block (last d)

structure Pair (x y : Ctrl F P) (M B T A d : Nat) (r : Roster) (g : Nat→Nat)
    (plus : Bool) : Prop where
  data : Image y M B T r g
  left : Block y.index A (group M r g plus true)
  right : Block y.index (A+(group M r g plus true).length) (group M r g plus false)
  mid : y.index (d+1)=A+(group M r g plus true).length
  again : y.index (d+2)=A+(group M r g plus true).length
  stop : y.index (d+3)=A+(group M r g plus true).length+(group M r g plus false).length
  keep : ∀ i,i<10 ∨ (21<i ∧ i≤d) ∨ d+3<i →
    i<A ∨ A+(group M r g plus true).length+(group M r g plus false).length≤i →
      y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}


theorem pairRun (sc : Scalars P) (u : Input F P) (plus : Bool)
    (h : Image x M B T r g) (lay : Layout M B T Q)
    (l : Q≤A) (hi : A+2*M≤Q+4*M) (d₁ : 27≤d) (d₂ : d≤31) (addr : x.index d=A) :
    ∃ y, Runs sc u (pair d plus) x y (36*M+17) ∧ Pair x y M B T A d r g plus := by
  have low := lay.lo
  have leftSize := bound M r g plus true
  have rightSize := bound M r g plus false
  let p := A+(group M r g plus true).length
  let q := p+(group M r g plus false).length
  let start := after sc x (first d plus)
  have i₀ : Runs sc u (block (first d plus)) x start 2 := straight sc u x _
  have keep₀ (i : Nat) (a : i<10 ∨ 21<i) : start.index i=x.index i := by
    simp [start,first,after,act,setI,put,show i≠14 by omega,show i≠16 by omega]
  have s := h.copy (y:=start) lay (fun i e _=>keep₀ i (by omega))
  obtain ⟨v,i₁,j⟩ := passRun (plus:=plus) sc u true s lay l (by omega)
    (show start.index 14=A from addr) rfl
  let m := after sc v (middle d)
  have i₂ : Runs sc u (block (middle d)) v m 2 := straight sc u v _
  have keep₂ (i : Nat) (a : i≤d ∨ d+2<i) : m.index i=v.index i := by
    simp [m,middle,after,act,setI,put,show i≠d+1 by omega,show i≠d+2 by omega]
  have m₁ : m.index (d+1)=p := by
    simp [m,middle,after,act,setI,put,show d+1≠d+2 by omega,j.target,p]
  have m₂ : m.index (d+2)=p := by
    simp [m,middle,after,act,setI,put,j.target,p]
  have mid := j.image.copy (y:=m) lay (fun i a _=>keep₂ _ (by omega))
  obtain ⟨w,i₃,k⟩ := passRun (plus:=plus) sc u false mid lay
    (show Q≤p by omega) (by omega)
    ((keep₂ _ (by omega)).trans j.target) ((keep₂ _ (by omega)).trans j.tag)
  let y := after sc w (last d)
  have i₄ : Runs sc u (block (last d)) w y 1 := straight sc u w _
  have keep₄ (i : Nat) (a : i≠d+3) : y.index i=w.index i := by
    simp [y,last,after,act,setI,put,a]
  have m₃ : y.index (d+3)=q := by
    simp [y,last,after,act,setI,put,k.target,q]
  have prior (i : Nat) (e : i<10 ∨ 21<i) (a : i<p) (b : i≠d+3) : y.index i=m.index i :=
    (keep₄ _ b).trans (k.frame.keep _ e (.inl a))
  refine ⟨y,(i₀.seq (i₁.seq (i₂.seq (i₃.seq i₄)))).mono (by omega),
    k.image.copy lay (fun i a _=>keep₄ _ (by omega)),?_,?_,
    (prior _ (by omega) (by omega) (by omega)).trans m₁,
    (prior _ (by omega) (by omega) (by omega)).trans m₂,m₃,?_,
    k.frame.field.trans j.frame.field,k.frame.val.trans j.frame.val,k.frame.res.trans j.frame.res⟩
  · exact j.data.copy (fun i a b=>(prior i (by omega) b (by omega)).trans (keep₂ _ (by omega)))
  · exact k.data.copy (fun i a _=>keep₄ _ (by omega))
  intro i e a
  exact (keep₄ i (by omega)).trans ((k.frame.keep i (by omega) (by omega)).trans
    ((keep₂ i (by omega)).trans ((j.frame.keep i (by omega) (by omega)).trans (keep₀ i (by omega)))))

#print axioms pairRun
end PortClass
