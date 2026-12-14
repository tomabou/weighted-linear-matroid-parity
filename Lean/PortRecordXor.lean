import PortRecordQuota

/-! Both endpoints receive the source role exactly if one of the
two permanent slot codes is the row code. Off-panel pairs are included. -/
namespace PortRecordStart
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster)
set_option maxHeartbeats 900000

def xorWord (a b : Nat) :=
  if (decide (a=1) ^^ decide (b=1)) then 1 else 2

def classAt (r : Roster) (i : Nat) :=
  xorWord (r (2*(i/2))).code (r (2*(i/2)+1)).code

def put (v : Nat) := block [.lit 20 v]
def choose := equal 18 16 (equal 19 16 (put 2) (put 1)) (equal 19 16 (put 1) (put 2))
def readPair : List Atom := [.get 18 12,.inc 12,.get 19 12,.inc 12]
def writePair : List Atom :=
  [.save 14 20,.inc 14,.save 14 20,.inc 14,.inc 15,.inc 15]
def classify := block readPair ;;ₚ choose ;;ₚ block writePair

variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {i n a b B T : Nat} {r : Roster}

structure Offset (x : Ctrl F P) (B T i : Nat) : Prop where
  src : x.index 12=T+2*i
  dst : x.index 14=B+2*i
  cursor : x.index 15=2*i
  one : x.index 16=1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

theorem chooseRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (one : x.index 16=1) :
    Runs sc u choose x (setI x 20 (xorWord (x.index 18) (x.index 19))) 7 := by
  have w (v : Nat) : Runs sc u (put v) x (setI x 20 v) 1 := straight sc u x _
  by_cases a : x.index 18=x.index 16
  · by_cases b : x.index 19=x.index 16
    · simp only [xorWord,a,b,one];exact (Runs.eq a (Runs.eq b (w 2) _) _).mono (by decide)
    · have h : x.index 19 ≠ 1 := one ▸ b
      rw [show xorWord (x.index 18) (x.index 19)=1 by simp [xorWord,a,one,h]]
      exact (Runs.eq a (Runs.ne b (w 1) _) _).mono (by decide)
  have h : x.index 18 ≠ 1 := one ▸ a
  by_cases b : x.index 19=x.index 16
  · rw [show xorWord (x.index 18) (x.index 19)=1 by simp [xorWord,b,one,h]]
    exact (Runs.ne a (Runs.eq b (w 1) _) _).mono (by decide)
  have k : x.index 19 ≠ 1 := one ▸ b
  rw [show xorWord (x.index 18) (x.index 19)=2 by simp [xorWord,h,k]]
  exact Runs.ne a (Runs.ne b (w 2) _) _

omit [DecidableEq F] [DecidableLE P] in
theorem wrote (sc : Scalars P) (h : 103≤x.index 14) :
    let y := after sc x writePair
    y.index (x.index 14)=x.index 20 ∧ y.index (x.index 14+1)=x.index 20 ∧
    y.index 14=x.index 14+2 ∧ y.index 15=x.index 15+2 ∧
    ∀ j,j≠14 → j≠15 → j<x.index 14 ∨ x.index 14+2≤j → y.index j=x.index j := by
  intro y
  have l (j : Nat) (hj : j<103) : j≠x.index 14 := by omega
  have l' (j : Nat) (hj : j<103) : j≠x.index 14+1 := by omega
  have a : x.index 14≠14 := by omega
  have b : x.index 14≠15 := by omega
  have c : x.index 14+1≠14 := by omega
  have d : x.index 14+1≠15 := by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try intro j k m hx
  all_goals simp [y,writePair,after,act,setI,ParityMachine.put,a,b,c,d,l 14 (by decide),
      l 15 (by decide),l 20 (by decide),l' 14 (by decide),l' 15 (by decide)]
  all_goals grind

theorem classifyRun (sc : Scalars P) (u : Input F P) (h : Offset x B T i)
    (source : 103≤T) (dest : 103≤B) (e : x.index (T+2*i)=(r (2*i)).code)
    (d : x.index (T+(2*i+1))=(r (2*i+1)).code) :
    ∃ y, Runs sc u classify x y 17 ∧ PortClass.Frame x y (B+2*i) (B+2*i+2) ∧
      Offset y B T (i+1) ∧ y.index (B+2*i)=classAt r (2*i) ∧
      y.index (B+(2*i+1))=classAt r (2*i+1) := by
  let w := after sc x readPair
  have hread : Runs sc u (block readPair) x w 4 := straight sc u x _
  have val : xorWord (w.index 18) (w.index 19)=
      xorWord (r (2*i)).code (r (2*i+1)).code := by
    rw [← Nat.add_assoc T (2*i) 1] at d
    simp [w,readPair,after,act,setI,ParityMachine.put,h.src,show T+2*i+1≠18 by omega,e,
      show T+2*i≠11 by omega,d]
  let v := setI w 20 (xorWord (r (2*i)).code (r (2*i+1)).code)
  have hchoose : Runs sc u choose w v 7 := by
    unfold v;rw [←val];exact chooseRun sc u w h.one
  have out : v.index 14=B+2*i := h.dst
  have inp : v.index 12=T+2*(i+1) := by
    change x.index 12+1+1=_
    rw [h.src];omega
  obtain ⟨a,b,m,k,f⟩ := wrote sc (x:=v) (by omega)
  rw [out] at a b m f
  have j : v.index 15=2*i := h.cursor
  rw [j] at k
  refine ⟨_,hread.seq (hchoose.seq (straight sc u v writePair)),⟨?_,rfl,rfl,rfl⟩,
    ⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro q lo hi
    rw [f q (by omega) (by omega) hi]
    simp [v,w,readPair,after,act,setI,ParityMachine.put,show q≠20 by omega,
      show q≠12 by omega,show q≠19 by omega,show q≠18 by omega]
  · rw [f 12 (by decide) (by decide) (by omega),inp]
  · rw [m];omega
  · rw [k];omega
  · rw [f 16 (by decide) (by decide) (by omega)];exact h.one
  · rw [a,classAt,show (2*i)/2=i by omega];rfl
  rw [←Nat.add_assoc B (2*i) 1,b,classAt,show (2*i+1)/2=i by omega];rfl

#print axioms chooseRun
#print axioms wrote
#print axioms classifyRun

end PortRecordStart
