import PortArmClimb
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Two disjoint length-N predecessor stacks. Four low cursor registers
give half-open views on the two completed stacks. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open ForestLine.Executable (Book Desk Cutout trim)
namespace Stack
variable {s : Book P} {z₀ z₁ xs ys : List Nat} {E H V J a c d e h r : Nat}

structure View (T N : Nat) (x : Ctrl F P) (a b : Nat) (xs : List Nat) : Prop where
  pile : Pile T x (x.index a) (x.index b) xs
  lo : limit T N≤x.index a
  hi : x.index b≤T+8*N
  fit : ∀ j∈xs,j<N

theorem View.le (h : View T N x a b xs) : x.index a≤x.index b :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h.pile.len)

theorem View.move (h : View T N x a b xs) (l : y.index a=x.index a)
    (r : y.index b=x.index b) (same : ∀ i,x.index a≤i→i<x.index b→y.index i=x.index i) :
    View T N y a b xs := by
  exact ⟨by rw [l,r];exact h.pile.move same,by rw [l];exact h.lo,by rw [r];exact h.hi,h.fit⟩

structure Shift (x y : Ctrl F P) (B E : Nat) : Prop where
  same : ∀ i,i≠11→i≠20→i≠21→i<B ∨ E≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def launch (src k : Nat) :=
  block [.mov 20 27,.mov 21 27] ;;ₚ hop 20 src 2 ;;ₚ hop 21 1 k ;;ₚ block [.lit 11 0]

def pour (src k l r : Nat) :=
  launch src k ;;ₚ block [.mov r 21] ;;ₚ climb ;;ₚ block [.mov l 21]


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem launchRun (sc : Scalars P) (u : Input F P)
    (base : x.index 27=T) (dim : x.index 1=N)
    (input : x.index a=i) (id : 30≤a) (small : i<N) (k : Nat) (cap : k≤8) :
    ∃ y, Runs sc u (launch a k) x y (16*N+7) ∧ Shift x y 0 0 ∧
      y.index 20=slot T i ∧ y.index 21=T+k*N ∧ y.index 11=0 := by
  let v := setI (setI x 20 T) 21 T
  have start : Runs sc u (block [.mov 20 27,.mov 21 27]) x v 2 := by
    have r := straight sc u x [.mov 20 27,.mov 21 27]
    simp only [after,act,base,set_ne _ _ (show 27≠20 by decide)] at r
    exact r
  have read := hopRun sc u v 20 a 2 (by omega) (by decide) (by omega)
  rw [show v.index a=i by unfold v;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),input]] at read
  let b := jumped v 20 2 i
  have e := hopRun sc u b 21 1 k (by decide) (by decide) (by decide)
  rw [show b.index 1=N by simp [b,v,jumped,setI,put,dim]] at e
  let y := setI (jumped b 21 k N) 11 0
  have reset : Runs sc u (block [.lit 11 0]) (jumped b 21 k N) y 1 := straight sc u _ _
  have bound := Nat.mul_le_mul_left N cap
  refine ⟨y,(start.seq (read.seq (e.seq reset))).mono (by rw [Nat.mul_add N k 3];omega),
    ⟨?_,rfl,rfl,rfl⟩,?_,?_,set_eq _ _ _⟩
  · intro j h₁ h₂ h₃ _;unfold y b v jumped;repeat rw [set_ne _ _ (by omega)]
  · simp [y,b,v,jumped,setI,put,slot,Nat.mul_comm]
  · simp [y,b,v,jumped,setI,put,Nat.mul_comm]

theorem pourRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (base : x.index 27=T) (dim : x.index 1=N)
    (dir : Directory T N x s) (input : x.index a=i) (id : 30≤a)
    (small : i<N) (way : Journey s N i xs)
    (k l r : Nat) (k₀ : 7≤k) (k₁ : k≤8) (left : 12≤l) (ord : l<r) (right : r≤15) :
    ∃ y, Runs sc u (pour a k l r) x y (23*N+10) ∧
       (∀ j,j≠11→j≠20→j≠21→j≠l→j≠r→j<T+(k-1)*N ∨ T+k*N≤j→y.index j=x.index j) ∧
       y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧ View T N y l r xs ∧
       y.index r=T+k*N := by
  obtain ⟨z,e,m,v,w,zero⟩ := launchRun sc u base dim input id small k k₁
  let b := setI z r (z.index 21)
  let B := T+k*N-xs.length
  have len := way.size
  have eq : (k-1)*N+N=k*N := by rw [←Nat.succ_mul, show (k-1).succ=k by omega]
  have hi := Nat.mul_le_mul_right N k₁
  have lo := Nat.mul_le_mul_right N k₀
  have safe : limit T N≤B := by unfold limit B;omega
  have loT : T≤B := by unfold limit at safe;omega
  have stay (j : Nat) (a' : j≠11) (b' : j≠20) (c' : j≠21) (d' : j≠r) :
      b.index j=x.index j := (set_ne _ _ d').trans (m.same _ a' b' c' (by omega))
  have exec : Runs sc u (block [.mov r 21]) z b 1 := straight sc u _ _
  have copy := dir.copy (y:=b) (fun j ll _=>stay j (by omega) (by omega) (by omega) (by omega))
  obtain ⟨c,run,n,data,cur⟩ := climbRun sc u low safe (E:=T+k*N) (by unfold B;omega)
    copy way.rise ((set_ne _ _ (by omega)).trans v) ((set_ne _ _ (by omega)).trans w)
    ((set_ne _ _ (by omega)).trans zero)
  let y := setI c l (c.index 21)
  have close : Runs sc u (block [.mov l 21]) c y 1 := straight sc u _ _
  have right' : y.index r=T+k*N :=
    (set_ne _ _ (by omega)).trans ((n.same _ (by omega) (by omega)).trans ((set_eq _ _ _).trans w))
  refine ⟨y,(e.seq (exec.seq (run.seq close))).mono (by omega),?_,n.field.trans m.field,n.val.trans m.val,
    n.res.trans m.res,⟨?_,?_,by omega,way.rise.bounded⟩,right'⟩
  · intro j h₁ h₂ h₃ h₄ h₅ bd
    exact (set_ne _ _ h₄).trans ((n.same _ (by omega) (by unfold B;omega)).trans
      (stay _ h₁ h₂ h₃ h₅))
  · rw [right',show y.index l=B from (set_eq _ _ _).trans cur]
    exact data.move (fun j a _=>set_ne _ _ (by omega))
  · rw [show y.index l=B from (set_eq _ _ _).trans cur];exact safe

#print axioms pourRun
end Stack
end PortArm
