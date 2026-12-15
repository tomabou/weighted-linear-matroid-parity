import WordFieldBootTail
/-! Exact unary quotient and first-absent-slot loops, used once after
launch to recover dimensions from the posted axis directory. -/
namespace WordRAM.FieldCPU.Seal
open Lean.Grind StencilCode
open RollCode (Tape setI)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilPort (header)
open StencilStartup (directory)
open PortController (span)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {X Y Z : Tape F} {d p n k m N i j D a : Nat} {T : TensorBlocks.Table}
  {u : ParityCode.Input F P}

def divide (d i j k : Nat) := block [.set i 0,.set j 0] ;;ₜ
  .loop i d (.part (RollLoops.bump i k) ;;ₜ .atom (.inc j))

structure Times (X Y : Tape F) (i j k n : Nat) : Prop where
  same : Y.mem=X.mem
  frame : ∀r,r≠i → r≠j → Y.ix r=X.ix r
  mul : Y.ix i=n*k
  value : Y.ix j=n

theorem quotient (p : X.ix d=n*k) (pos : 0<k) (lo : d≠i) (hi : d≠j) (ne : i≠j) :
    ∃Y,Runs (divide d i j k) X Y (n*(k+3)+3) ∧ Times X Y i j k n := by
  let ls : List Atom := [.set i 0,.set j 0]
  have seed : Times X (after X ls) i j k 0 := by
    refine ⟨rfl,?_,?_,by simp [ls,after,act,setI,ParityMachine.put]⟩
    · intro r e f;simp [ls,after,act,setI,ParityMachine.put,e,f]
    simp [ls,after,act,setI,ParityMachine.put,ne]
  obtain ⟨Y,r,h⟩:=iterate (i:=i) (j:=d) (n:=n) (k:=k+1)
    (body:=.part (RollLoops.bump i k) ;;ₜ .atom (.inc j))
    (fun n Y=>Times X Y i j k n) seed (by
      intro t lt Z z
      refine ⟨?_,_,(part (RollLoops.incs Z i k)).seq (Runs.atom _ _),z.same,?_,?_,?_⟩
      · rw [z.mul,z.frame d lo hi,p];exact Nat.mul_lt_mul_of_pos_right lt pos
      · intro r e f;simp [act,setI,ParityMachine.put,e,f,z.frame r e f]
      · simp [act,setI,ParityMachine.put,ne,z.mul,Nat.succ_mul]
      simp [act,setI,ParityMachine.put,Ne.symm ne,z.value]) (by
      intro Z z;rw [z.frame d lo hi,z.mul,p];exact Nat.le_refl _)
  exact ⟨_,((straight X ls).seq r).mono (by change 2+(n*(k+3)+1)≤_;omega),h⟩

def marker (D N i : Nat) := D+11*N+3*i+2

def labels (D N m : Nat) (X : Tape F) :=
  (∀i<m,X.ix (marker D N i)<N) ∧ X.ix (marker D N m)=N+1

def start : List Atom := [.set 12 0,.get 14 11]
def step : List Atom := [.inc 11,.inc 11,.inc 11,.inc 12,.get 14 11]
def read (d : Nat) := block start ;;ₜ .loop 14 d (block step)

structure At (D N i : Nat) (X Y : Tape F) : Prop where
  same : Y.mem=X.mem
  frame : ∀r,r≠11 → r≠12 → r≠14 → Y.ix r=X.ix r
  tag : Y.ix 11=marker D N i
  value : Y.ix 12=i
  endAt : Y.ix 14=X.ix (marker D N i)

theorem active (p : X.ix d=N) (lo : 22≤d) (q : X.ix 11=marker D N 0)
    (h : labels D N m X) (high : 22≤D) :
    ∃Y,Runs (read d) X Y (m*7+3) ∧ At D N m X Y := by
  have seed : At D N 0 X (after X start) := by
    refine ⟨rfl,?_,q,rfl,?_⟩
    · intro r e f g;simp [start,after,act,setI,ParityMachine.put,e,f,g]
    simp only [start,after,act,setI,ParityMachine.put,q,marker];grind
  obtain ⟨Y,r,w⟩:=iterate (i:=14) (j:=d) (n:=m) (k:=5)
    (body:=block step) (fun i Y=>At D N i X Y) seed (by
      intro i lt Z z
      refine ⟨?_,_,straight Z step,z.same,?_,?_,?_,?_⟩
      · rw [z.endAt,z.frame d (by omega) (by omega) (by omega),p];exact h.1 i lt
      · intro r e f g;simp [step,after,act,setI,ParityMachine.put,e,f,g,z.frame r e f g]
      · change Z.ix 11+1+1+1=marker D N (i+1)
        rw [z.tag];unfold marker;omega
      · exact congrArg Nat.succ z.value
      have e : Z.ix 11+1+1+1=marker D N (i+1) := by rw [z.tag];unfold marker;omega
      have hd : 22≤marker D N (i+1) := by unfold marker;omega
      have hz:=z.frame (marker D N (i+1)) (by omega) (by omega) (by omega)
      simp only [step,after,act,setI,ParityMachine.put];grind) (by
      intro Z z;rw [z.endAt,z.frame d (by omega) (by omega) (by omega),p,h.2];omega)
  exact ⟨_,((straight X start).seq r).mono (by change 2+_≤_;omega),w⟩

#print axioms active
#print axioms quotient
end WordRAM.FieldCPU.Seal
