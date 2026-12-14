import PortShadowDispatch
/-! A bounded scatter into an arbitrary clear role or roster bank. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

def scatterOne :=
  (block [.mov 28 12,.get 29 27] ;;ₚ hop 28 29 1) ;;ₚ block [.save 28 30,.inc 27]

theorem one (sc : Scalars P) (u : Input F P)
    (lo : 49≤T) (pre : 49≤X) (base : x.index 12=T) (atx : x.index 27=X)
    (label : x.index X=i) (slot : x.index 30=k) :
    ∃y,Runs sc u scatterOne x y (4*i+6) ∧ Patch x y (T+i) (T+i+1) ∧
      y.index 27=X+1 ∧ y.index 30=k ∧ y.index (T+i)=k := by
  let a := after sc x [.mov 28 12,.get 29 27]
  have q := hopRun sc u a 28 29 1 (by decide) (by decide) (by decide)
  have lab : a.index 29=i := by
    change (setI x 28 (x.index 12)).index (x.index 27)=i
    rw [atx,set_ne _ _ (by omega),label]
  rw [lab] at q
  let b := jumped a 28 1 i
  have cur : b.index 28=T+i := by
    change x.index 12+i*1=_
    rw [base,Nat.mul_one]
  have kept (j : Nat) (a₁ : j≠11) (a₂ : j≠28) (a₃ : j≠29) : b.index j=x.index j := by
    simp only [b,a,jumped,after,act];repeat rw [set_ne _ _ (by omega)]
  have pc := (kept 27 (by decide) (by decide) (by decide)).trans atx
  have col := (kept 30 (by decide) (by decide) (by decide)).trans slot
  let y := after sc b [.save 28 30,.inc 27]
  have rwx : y=setI (setI b (T+i) k) 27 (X+1) := by
    simp only [y,after,act,cur,col]
    rw [set_ne _ _ (by omega),pc]
  have r : Runs sc u (block [.mov 28 12,.get 29 27]) x a 2 := straight sc u _ _
  have s : Runs sc u (block [.save 28 30,.inc 27]) b y 2 := straight sc u _ _
  refine ⟨y,((r.seq q).seq s).mono (by omega),⟨?_,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro j lo' hi
    unfold fixed at lo'
    rw [rwx,set_ne _ _ (by omega),set_ne _ _ (by omega)]
    exact kept _ (by omega) (by omega) (by omega)
  · rw [rwx,set_eq]
  · rw [rwx,set_ne _ _ (by omega),set_ne _ _ (by omega),col]
  rw [rwx,set_ne _ _ (by omega),set_eq]

def scatter (e : Nat) := loop (.le e 27) scatterOne

theorem scatterRun (sc : Scalars P) (u : Input F P)
    (raw : Raw x X xs) (bounded : ∀i∈xs,i<N)
    (lo : 49≤T) (hi : T+N≤X)
    (base : x.index 12=T) (atx : x.index 27=X) (slot : x.index 30=k)
    (stop : x.index d=X+xs.length) (reg : 12≤d ∧ d≤26) :
    ∃y,Runs sc u (scatter d) x y (xs.length*(4*N+8)+1) ∧
      Patch x y T (T+N) ∧ ∀i<N,y.index (T+i)=if i∈xs then k else x.index (T+i) := by
  induction xs generalizing x X with
  | nil =>
    have done : test x (.le d 27) := by rw [test,stop,atx,List.length_nil];omega
    exact ⟨x,(Runs.stop sc u done scatterOne).mono (by omega),Patch.refl _ _ _,fun _ _=>by simp⟩
  | cons i xs ih =>
    rw [List.length_cons] at stop ⊢
    have go : ¬test x (.le d 27) := by rw [test,stop,atx];omega
    have fit := bounded i List.mem_cons_self
    obtain ⟨y,p,f,a,b,c⟩ := one sc u lo (by omega) base atx raw.1 slot
    have frame := f.widen (Nat.le_add_right T i) (show T+i+1≤T+N by omega)
    have tail := raw.2.keep frame (by omega) (by omega)
    obtain ⟨z,q,g,ind⟩ := ih tail (fun _ a=>bounded _ (List.mem_cons_of_mem _ a))
      (by omega) ((frame.low lo (by decide) (by decide)).trans base) a b
      (by rw [frame.low lo (by omega) (by omega),stop];omega)
    refine ⟨z,(Runs.again go p q).mono ?_,frame.trans g,?_⟩
    · rw [Nat.succ_mul xs.length (4*N+8)];omega
    intro j lt
    rw [ind j lt]
    by_cases eq : j=i
    · subst j; simp [c]
    rw [f.high (by omega) (by omega)]
    simp [eq]

def writeGroup (b e k : Nat) := block [.mov 27 b,.lit 30 k] ;;ₚ scatter e

theorem groupRun (sc : Scalars P) (u : Input F P) (k : Nat)
    (raw : Raw x X xs) (bounded : ∀i∈xs,i<N)
    (lo : 49≤T) (hi : T+N≤X)
    (base : x.index 12=T) (fromX : x.index r=X)
    (stop : x.index d=X+xs.length) (reg : 12≤d ∧ d≤26) :
    ∃y,Runs sc u (writeGroup r d k) x y (xs.length*(4*N+8)+3) ∧
      Patch x y T (T+N) ∧ ∀i<N,y.index (T+i)=if i∈xs then k else x.index (T+i) := by
  let v := setI (setI x 27 (x.index r)) 30 k
  have p : Runs sc u (block [.mov 27 r,.lit 30 k]) x v 2 := straight sc u x _
  have f : Patch x v T T := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i h _
    unfold fixed at h
    unfold v;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  obtain ⟨y,q,g,a⟩ := scatterRun sc u (raw.keep f (by omega) (by omega)) bounded lo hi
    ((f.low lo (by decide) (by decide)).trans base)
    (by unfold v;rw [set_ne _ _ (by decide),set_eq,fromX])
    (by unfold v;rw [set_eq]) ((f.low lo (by omega) (by omega)).trans stop) reg
  refine ⟨y,(p.seq q).mono (by omega),f.append g (by omega) (by omega),?_⟩
  intro j lt;rw [a _ lt,f.high (by omega) (by omega)]

#print axioms one
#print axioms scatterRun
#print axioms groupRun

end PortSeat
