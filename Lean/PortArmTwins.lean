import PortArmOpen
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Initial two-word label records. N is even (64n). Each iteration
writes both members of the original pair, then increments the owner
pointer by four. There is no unit-cost division instruction. -/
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

def cell : List Atom := [.save 12 19,.inc 12,.inc 15,.save 12 15,.inc 12]
def twin := block cell ;;ₚ block cell ;;ₚ PortChart.Replay.many 19 4
def pairs := loop (.le 1 15) twin

structure Reg (T N i k : Nat) (x : Ctrl F P) : Prop where
  cursor : x.index 12=slot T i
  target : x.index 19=owner T N k
  label : x.index 15=i
  dim : x.index 1=N

structure Wrote (T N i : Nat) (x y : Ctrl F P) : Prop where
  frame : Keep x y 10 23 T (slot T i)
  addr : ∀ j,j<i→y.index (slot T j)=owner T N (j/2)
  name : ∀ j,j<i→y.index (slot T j+1)=j+1

theorem Wrote.zero (T N : Nat) (x : Ctrl F P) : Wrote T N 0 x x :=
  ⟨Keep.refl _ _ _ _ _,fun _ l=>False.elim (Nat.not_lt_zero _ l),
    fun _ l=>False.elim (Nat.not_lt_zero _ l)⟩


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem cellRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (state : Reg T N i k y) (key : i/2=k) (w : Wrote T N i x y) :
    ∃ z, Runs sc u (block cell) y z 5 ∧ Reg T N (i+1) k z ∧ Wrote T N (i+1) x z := by
  let A := slot T i
  have lo : 36<A := by unfold A slot;omega
  let a := setI y A (owner T N k)
  let b := setI a 12 (A+1)
  let c := setI b 15 (i+1)
  let d := setI c (A+1) (i+1)
  let z := setI d 12 (A+1+1)
  have first : act sc y (.save 12 19)=a := by rw [act,state.cursor,state.target]
  have second : act sc a (.inc 12)=b := by
    rw [act,show a.index 12=A from (set_ne _ _ (by omega)).trans state.cursor]
  have third : act sc b (.inc 15)=c := by
    rw [act,show b.index 15=i from
      (set_ne _ _ (by decide)).trans ((set_ne _ _ (by omega)).trans state.label)]
  have fourth : act sc c (.save 12 15)=d := by
    rw [act,show c.index 12=A+1 from
      (set_ne _ _ (by decide)).trans (set_eq _ _ _),show c.index 15=_ from set_eq _ _ _]
  have fifth : act sc d (.inc 12)=z := by
    rw [act,show d.index 12=A+1 from
      (set_ne _ _ (by omega)).trans ((set_ne _ _ (by decide)).trans (set_eq _ _ _))]
  have run : Runs sc u (block cell) y z 5 := by
    have e := straight sc u y cell
    simp only [cell,after,first,second,third,fourth,fifth] at e
    exact e
  have keep (j : Nat) (ja : j≠12) (jb : j≠15) (jc : j≠A) (jd : j≠A+1) :
      z.index j=y.index j := by
    unfold z d c b a;repeat rw [set_ne _ _ (by omega)]
  have next : slot T (i+1)=A+1+1 := by unfold A slot;omega
  refine ⟨z,run,⟨by rw [next];exact set_eq _ _ _,
    (keep _ (by decide) (by decide) (by omega) (by omega)).trans state.target,?_,
    (keep _ (by decide) (by decide) (by omega) (by omega)).trans state.dim⟩,
    ⟨?_,w.frame.field,w.frame.val,w.frame.res⟩,?_,?_⟩
  · unfold z d c
    rw [set_ne _ _ (by decide),set_ne _ _ (by omega),set_eq]
  · intro j h l
    rw [next] at l
    have bd : T≤A := Nat.le_add_right _ _
    exact (keep _ (by omega) (by omega) (by omega) (by omega)).trans
      (w.frame.same _ h (by change j<T ∨ A≤j;omega))
  · intro j l
    by_cases q : j=i
    · subst j
      rw [key]
      change z.index A=_
      unfold z d c b a;repeat rw [set_ne _ _ (by omega)]
      rw [set_eq]
    have e : 36<slot T j ∧ slot T j<A := by unfold A slot;omega
    exact (keep _ (by omega) (by omega) (by omega) (by omega)).trans (w.addr j (by omega))
  · intro j l
    by_cases q : j=i
    · subst j
      change z.index (A+1)=_
      unfold z d;rw [set_ne _ _ (by omega),set_eq]
    have e : 36<slot T j+1 ∧ slot T j+1<A := by unfold A slot;omega
    exact (keep _ (by omega) (by omega) (by omega) (by omega)).trans (w.name j (by omega))

theorem pairsRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (even : N%2=0) (beg : Reg T N 0 0 x) :
    ∃ y, Runs sc u pairs x y (8*N+1) ∧ Keep x y 10 23 T (slot T N) ∧
      Slots T N y (fun i=>i/2) := by
  let I (k : Nat) (y : Ctrl F P) := Reg T N (2*k) k y ∧ Wrote T N (2*k) x y
  have start : I 0 x := ⟨beg,Wrote.zero _ _ _⟩
  have step (k : Nat) (sm : k<N/2) (y : Ctrl F P) (a : I k y) :
      ¬test y (.le 1 15) ∧ ∃ z,Runs sc u twin y z 14 ∧ I (k+1) z := by
    obtain ⟨b,e,m,w⟩ := cellRun sc u low a.1 (by omega) a.2
    obtain ⟨c,f,n,v⟩ := cellRun sc u low m (by omega) w
    have g := PortChart.Replay.manyRun sc u c 19 4
    rw [n.target] at g
    let z := setI c 19 (owner T N k+4)
    have eq : 2*(k+1)=2*k+1+1 := by omega
    have key : owner T N (k+1)=owner T N k+4 := by unfold owner;omega
    refine ⟨by rw [test,a.1.dim,a.1.label];omega,z,e.seq (f.seq g),?_⟩
    unfold I;rw [eq]
    exact ⟨⟨(set_ne _ _ (by decide)).trans n.cursor,by rw [key];exact set_eq _ _ _,
      (set_ne _ _ (by decide)).trans n.label,(set_ne _ _ (by decide)).trans n.dim⟩,
      ⟨fun _ l o=>(set_ne _ _ (by omega)).trans (v.frame.same _ l o),
        v.frame.field,v.frame.val,v.frame.res⟩,
      fun j l=>(set_ne _ _ (by unfold slot;omega)).trans (v.addr _ l),
      fun j l=>(set_ne _ _ (by unfold slot;omega)).trans (v.name _ l)⟩
  obtain ⟨y,e,_,out⟩ := iterate I start step (fun y h=>by rw [test,h.1.dim,h.1.label];omega)
  rw [show 2*(N/2)=N by omega] at out
  exact ⟨y,e.mono (by omega),out.frame,fun _ h=>by omega,out.addr,out.name⟩

#print axioms pairsRun
end Seed
end PortArm
