import PortArmTwins
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A separate N-record pass initializes all predecessor pointers,
gate fields, owner identifiers and old donor tags. The unused temporary
mark words are initialized as well. -/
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

open ForestLine.Executable (Book Desk Cutout)
open Stack (Keep)
open Donor (bank Tagged)
namespace Seed
variable {s : Book P} {M : Nat}

def putNext (a b : Nat) := block [.save a b,.inc a]
def fill := putNext 19 11 ;;ₚ putNext 19 11 ;;ₚ putNext 19 11 ;;ₚ putNext 19 15 ;;ₚ
  putNext 20 11 ;;ₚ block [.inc 15]
def rows := loop (.le 1 15) fill

structure Lane (T N k : Nat) (x : Ctrl F P) : Prop where
  dim : x.index 1=N
  zero : x.index 11=0
  label : x.index 15=k
  ownerPtr : x.index 19=owner T N k
  tagPtr : x.index 20=bank T N+k

structure Ledger (T N k : Nat) (x y : Ctrl F P) : Prop where
  frame : Keep x y 10 23 (slot T N) (T+9*N)
  prev : ∀ j,j<k→y.index (owner T N j+1)=0
  gate : ∀ j,j<k→y.index (owner T N j+2)=0
  name : ∀ j,j<k→y.index (owner T N j+3)=j
  tag : ∀ j,j<k→y.index (bank T N+j)=0

structure Stored (x y : Ctrl F P) (a t z : Nat) : Prop where
  cursor : y.index a=t+1
  wrote : y.index t=z
  same : ∀ j,j≠a→j≠t→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem putRun (sc : Scalars P) (u : Input F P) (a b : Nat) (addr : x.index a=t)
    (value : x.index b=k) (apart : a≠t) :
    ∃ y,Runs sc u (putNext a b) x y 2 ∧ Stored x y a t k := by
  let v := setI x t k
  let y := setI v a (t+1)
  have e : act sc x (.save a b)=v := by rw [act,addr,value]
  have m : act sc v (.inc a)=y := by rw [act,show v.index a=t from
    (set_ne _ _ apart).trans addr]
  have r := straight sc u x [.save a b,.inc a]
  simp only [after,e,m] at r
  exact ⟨y,r,set_eq _ _ _,(set_ne _ _ (Ne.symm apart)).trans (set_eq _ _ _),
    fun _ g h=>(set_ne _ _ g).trans (set_ne _ _ h),rfl,rfl,rfl⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Stored.reg (s : Stored x y a t k) (ti : 36<t) (eq : i≠a) (l : i≤36) :
    y.index i=x.index i := s.same _ eq (by omega)

structure Writes (x y : Ctrl F P) (A B k : Nat) : Prop where
  prev : y.index (A+1)=0
  gate : y.index (A+2)=0
  name : y.index (A+3)=k
  tag : y.index B=0
  same : ∀ j,j<10 ∨ 23<j→j<A ∨ A+4≤j→j≠B→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem fillRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (start : Lane T N k x) (sm : k<N) :
    ∃ y, Runs sc u fill x y 11 ∧ Lane T N (k+1) y ∧
      Writes x y (owner T N k) (bank T N+k) k := by
  let A := owner T N k
  let B := bank T N+k
  have hi : 36<A := by unfold A owner;omega
  have end' : A+4≤B := by unfold A B owner bank;omega
  obtain ⟨x₁,e₁,v₁⟩ := putRun sc u 19 11 start.ownerPtr start.zero
    (by change 19≠A;omega)
  have z₁ := (v₁.reg hi (by decide) (by decide)).trans start.zero
  obtain ⟨x₂,e₂,v₂⟩ := putRun sc u 19 11 v₁.cursor z₁
    (by change 19≠A+1;omega)
  have z₂ := (v₂.reg (by change 36<A+1;omega) (by decide) (by decide)).trans z₁
  obtain ⟨x₃,e₃,v₃⟩ := putRun sc u 19 11 v₂.cursor z₂
    (by change 19≠A+2;omega)
  have stay (i : Nat) (lo : i≤36) (ne : i≠19) : x₃.index i=x.index i :=
    (v₃.reg (by change 36<A+2;omega) ne lo).trans
    ((v₂.reg (by change 36<A+1;omega) ne lo).trans (v₁.reg hi ne lo))
  obtain ⟨x₄,e₄,v₄⟩ := putRun sc u 19 15 v₃.cursor
    ((stay _ (by decide) (by decide)).trans start.label) (by change 19≠A+3;omega)
  have still (i : Nat) (lo : i≤36) (ne : i≠19) : x₄.index i=x.index i :=
    (v₄.reg (by change 36<A+3;omega) ne lo).trans (stay _ lo ne)
  obtain ⟨x₅,e₅,v₅⟩ := putRun sc u 20 11
    ((still _ (by decide) (by decide)).trans start.tagPtr)
    ((still _ (by decide) (by decide)).trans start.zero) (by change 20≠B;omega)
  let y := setI x₅ 15 (x₅.index 15+1)
  have close : Runs sc u (block [.inc 15]) x₅ y 1 := straight sc u _ _
  have lowB : 36<B := by omega
  have base (i : Nat) (lo : i≤36) (ne : i≠19) (off : i≠20) : x₅.index i=x.index i :=
     (v₅.reg lowB off lo).trans (still _ lo ne)
  have tgt : y.index 19=owner T N (k+1) := by
    rw [show owner T N (k+1)=A+4 by unfold A owner;omega]
    exact (set_ne _ _ (by decide)).trans ((v₅.reg lowB (by decide) (by decide)).trans v₄.cursor)
  have ptr : y.index 20=bank T N+(k+1) := by
    rw [←Nat.add_assoc]
    exact (set_ne _ _ (by decide)).trans v₅.cursor
  have label : y.index 15=k+1 := (set_eq _ _ _).trans
    (congrArg Nat.succ ((base _ (by decide) (by decide) (by decide)).trans start.label))
  have mi := fun i (lo : i≤36) (a : i≠19) (b : i≠20) (c : i≠15) =>
    (show y.index i=x.index i from (set_ne _ _ c).trans (base _ lo a b))
  refine ⟨y,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq close)))),
    ⟨(mi _ (by decide) (by decide) (by decide) (by decide)).trans start.dim,
      (mi _ (by decide) (by decide) (by decide) (by decide)).trans start.zero,label,tgt,ptr⟩,
    ?_,?_,?_,?_,?_,v₅.field.trans (v₄.field.trans (v₃.field.trans (v₂.field.trans v₁.field))),
    v₅.val.trans (v₄.val.trans (v₃.val.trans (v₂.val.trans v₁.val))),
    v₅.res.trans (v₄.res.trans (v₃.res.trans (v₂.res.trans v₁.res)))⟩
  · change y.index (A+1)=0
    exact (set_ne _ _ (by omega)).trans ((v₅.same _ (by omega) (by change A+1≠B;omega)).trans
      ((v₄.same _ (by omega) (by change A+1≠A+3;omega)).trans
      ((v₃.same _ (by omega) (by change A+1≠A+2;omega)).trans v₂.wrote)))
  · change y.index (A+2)=0
    exact (set_ne _ _ (by omega)).trans ((v₅.same _ (by omega) (by change A+2≠B;omega)).trans
      ((v₄.same _ (by omega) (by change A+2≠A+3;omega)).trans v₃.wrote))
  · change y.index (A+3)=k
    exact (set_ne _ _ (by omega)).trans ((v₅.same _ (by omega) (by change A+3≠B;omega)).trans v₄.wrote)
  · change y.index B=0
    exact (set_ne _ _ (by omega)).trans v₅.wrote
  intro j l out n
  change j<A ∨ A+4≤j at out
  exact (set_ne _ _ (by omega)).trans ((v₅.same _ (by omega) n).trans
    ((v₄.same _ (by omega) (by change j≠A+3;omega)).trans
    ((v₃.same _ (by omega) (by change j≠A+2;omega)).trans
    ((v₂.same _ (by omega) (by change j≠A+1;omega)).trans
     (v₁.same _ (by omega) (by change j≠A;omega))))))

theorem rowsRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (start : Lane T N 0 x) :
    ∃ y, Runs sc u rows x y (13*N+1) ∧ Ledger T N N x y := by
  let I (k : Nat) (y : Ctrl F P) := Lane T N k y ∧ Ledger T N k x y
  have first : I 0 x := ⟨start,Keep.refl _ _ _ _ _,by intros;omega,by intros;omega,
    by intros;omega,by intros;omega⟩
  have step (k : Nat) (sm : k<N) (y : Ctrl F P) (h : I k y) :
      ¬test y (.le 1 15) ∧ ∃ z,Runs sc u fill y z 11 ∧ I (k+1) z := by
    obtain ⟨z,e,a,m⟩ := fillRun sc u low h.1 sm
    refine ⟨by rw [test,h.1.dim,h.1.label];omega,z,e,a,
      ⟨?_,m.field.trans h.2.frame.field,m.val.trans h.2.frame.val,m.res.trans h.2.frame.res⟩,
      ?_,?_,?_,?_⟩
    · intro j l q
      exact (m.same _ l (by unfold slot at q;unfold owner;omega)
        (by unfold slot at q;unfold bank;omega)).trans (h.2.frame.same _ l q)
    · intro j l;by_cases eq : j=k
      · subst j;exact m.prev
      exact (m.same _ (by unfold owner;omega) (by unfold owner;omega)
        (by unfold bank owner;omega)).trans (h.2.prev _ (by omega))
    · intro j l;by_cases eq : j=k
      · subst j;exact m.gate
      exact (m.same _ (by unfold owner;omega) (by unfold owner;omega)
        (by unfold bank owner;omega)).trans (h.2.gate _ (by omega))
    · intro j l;by_cases eq : j=k
      · subst j;exact m.name
      exact (m.same _ (by unfold owner;omega) (by unfold owner;omega)
        (by unfold bank owner;omega)).trans (h.2.name _ (by omega))
    intro j l;by_cases eq : j=k
    · subst j;exact m.tag
    exact (m.same _ (by unfold bank;omega) (by unfold owner bank;omega)
      (by omega)).trans (h.2.tag _ (by omega))
  obtain ⟨y,e,_,out⟩ := iterate I first step (fun y h=>by rw [test,h.1.dim,h.1.label];omega)
  exact ⟨y,e.mono (by omega),out⟩

#print axioms rowsRun
end Seed
end PortArm
