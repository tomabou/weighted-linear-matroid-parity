import PortArmChain
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A literal five-instruction backward stack fill. The stop test is a null
raw pointer; no stack length or table of depths is an input to this code. -/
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

structure Keep (x y : Ctrl F P) (a b B E : Nat) : Prop where
  same : ∀ i,i<a ∨ b<i → i<B ∨ E≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Keep.refl (x : Ctrl F P) (a b B E : Nat) : Keep x x a b B E :=
  ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩
theorem Keep.trans (f : Keep x y a b B E) (g : Keep y z a b B E) : Keep x z a b B E :=
  ⟨fun _ l h=>(g.same _ l h).trans (f.same _ l h),g.field.trans f.field,g.val.trans f.val,
    g.res.trans f.res⟩
theorem Keep.span (f : Keep x y a b B E) (la : c≤a) (lb : b≤d) (lB : V≤B) (lE : E≤H) :
    Keep x y c d V H :=
  ⟨fun _ l h=>f.same _ (by omega) (by omega),f.field,f.val,f.res⟩
theorem Keep.small (f : Untouched x y a b) (la : c≤a) (lb : b≤d) (V H : Nat) :
    Keep x y c d V H :=
  ⟨fun _ l _=>f.same _ (by omega),f.field,f.val,f.res⟩
theorem Keep.directory (f : Keep x y a b B E) (safe : b<T) (hi : limit T N≤B)
    (dir : Directory T N x s) : Directory T N y s :=
  dir.copy (fun k l h=>f.same _ (by omega) (by omega))

def step : List Atom := [.dec 21,.save 21 20,.get 20 20,.inc 20,.get 20 20]
def climb := loop (.le 20 11) (block step)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem read (sc : Scalars P) (u : Input F P)
    (low : 36<T) (hi : limit T N≤E) (dir : Directory T N x s) (small : i<N)
    (v : x.index 20=slot T i) (w : x.index 21=E+1) :
    ∃ y, Runs sc u (block step) x y 5 ∧ Keep x y 20 21 E (E+1) ∧
     y.index E=slot T i ∧ y.index 20=pointer T (s.prev (s.g.block i)) ∧ y.index 21=E := by
  let a := setI (setI x 21 E) E (slot T i)
  let b := setI a 20 (owner T N (s.g.block i))
  let c := setI b 20 (owner T N (s.g.block i)+1)
  let y := setI c 20 (pointer T (s.prev (s.g.block i)))
  have ineq := dir.slots.bounded _ small
  unfold limit at hi
  have first : act sc (act sc x (.dec 21)) (.save 21 20) = a := by
    rw [act,act,w,Nat.add_sub_cancel,set_eq,set_ne _ _ (by decide),v]
  have get : act sc a (.get 20 20)=b := by
    have e : a.index 20=slot T i := by unfold a;rw [set_ne _ _ (by omega),set_ne _ _ (by decide),v]
    rw [act,e];unfold a b
    rw [set_ne _ _ (by unfold slot;omega),set_ne _ _ (by unfold slot;omega),dir.slots.addr _ small]
  have inc : act sc b (.inc 20)=c := by rw [act,show b.index 20=_ from set_eq _ _ _]
  have last : act sc c (.get 20 20)=y := by
    rw [act,show c.index 20=_ from set_eq _ _ _]
    have e : c.index (owner T N (s.g.block i)+1)=pointer T (s.prev (s.g.block i)) := by
      unfold c b a
      rw [set_ne _ _ (by unfold owner;omega),set_ne _ _ (by unfold owner;omega),
        set_ne _ _ (by unfold owner;omega),set_ne _ _ (by unfold owner;omega),dir.links.prev _ ineq]
    rw [e]
  have run := straight sc u x step
  simp only [step,after,first,get,inc,last] at run
  refine ⟨y,run,⟨?_,rfl,rfl,rfl⟩,?_,set_eq _ _ _,?_⟩
  · intro i l h;unfold y c b a
    repeat rw [set_ne _ _ (by omega)]
  · unfold y c b a
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  · unfold y c b a
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]

theorem climbRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (hi : limit T N≤B) (len : B+xs.length=E)
    (dir : Directory T N x s) (h : Rise s N i xs)
    (v : x.index 20=slot T i) (w : x.index 21=E) (zero : x.index 11=0) :
    ∃ y, Runs sc u climb x y (7*xs.length+1) ∧ Keep x y 20 21 B E ∧
      Pile T y B E xs ∧ y.index 21=B := by
  induction h generalizing x E with
  | @root i small eq =>
    simp at len
    rw [← len] at w ⊢
    obtain ⟨y,run,m,left,link,cursor⟩ := read sc u low hi dir small v w
    rw [eq,pointer] at link
    have used : ¬test x (.le 20 11) := by rw [test,v,zero];unfold slot;omega
    have stop : test y (.le 20 11) := by rw [test,link];omega
    exact ⟨y,Runs.again used run (Runs.stop sc u stop _),m,⟨rfl,left,True.intro⟩,cursor⟩
  | @next i j xs small eq _ ih =>
    simp at len
    let A := B+xs.length
    have len' : A+1=E := by unfold A;omega
    rw [← len'] at w ⊢
    obtain ⟨mid,step,m,stored,link,cursor⟩ :=
      read sc u low (Nat.le_trans hi (Nat.le_add_right B xs.length)) dir small v w
    rw [eq,pointer] at link
    have lowA : 36≤A := by unfold A;unfold limit at hi;omega
    have z : mid.index 11=0 := (m.same 11 (by decide) (by omega)).trans zero
    obtain ⟨y,run,m',pile,done⟩ := ih rfl (m.directory (by omega) (by omega) dir) link cursor z
    have used : ¬test x (.le 20 11) := by rw [test,v,zero];unfold slot;omega
    have last : y.index A=slot T j := (m'.same A (by omega) (by omega)).trans stored
    refine ⟨y,(Runs.again used step run).mono (by simp;omega),
      (m.span (by decide) (by decide) (by omega) (by omega)).trans
       (m'.span (by decide) (by decide) (by omega) (by omega)),
      pile.snoc last,done⟩

#print axioms climbRun
end Stack
end PortArm
