import PortRosterBranch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Fixed reads and writes for three *disjoint* lanes. Even the
unselected lanes can safely be re-stored, preserving their old value. -/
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


def getWord (t : Table) (u : Input F P) (x : Ctrl F P) (i : Nat) : Word :=
  ⟨x.index (extent t u+i),x.index (queueBase t u+i),x.index (queueBase t u+64*u.n+i)⟩

def fetch := block [.get 19 12,.get 20 10,.get 21 14]
def save := block [.save 12 19,.save 10 20,.save 14 21]
def nextWord := block [.inc 10,.inc 12,.inc 14,.inc 15]

def Apart (t : Table) (u : Input F P) (i k : Nat) : Prop :=
  k≠extent t u+i ∧ k≠queueBase t u+i ∧ k≠queueBase t u+64*u.n+i

theorem apartLow {k : Nat} (l : k≤49) : Apart t u i k := by
  have := bounds t u;unfold Apart;omega

theorem apartHeader : Apart t u i (header t) := by
  have := bounds t u;unfold Apart;omega

theorem apartElse {k : Nat} (lt : i<64*u.n) (q : k<queueBase t u ∨ positions t u≤k)
    (e : k<extent t u ∨ extent t u+64*u.n≤k) : Apart t u i k := by
  unfold positions at q;unfold Apart;omega

theorem getWord.same (a : ∀ k, 49<k → y.index k=x.index k) (t : Table) (u : Input F P) (i : Nat) :
    getWord t u y i=getWord t u x i := by
  have := bounds t u
  unfold getWord
  rw [a _ (by omega),a _ (by omega),a _ (by omega)]

theorem Finger.keep (h : Finger t u x i) (f : ∀ k, k≤18 ∨ k=header t → y.index k=x.index k) :
    Finger t u y i := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals rw [f _ (by omega)]
  exact h.zero
  exact h.one
  exact h.two
  exact h.three
  exact h.left
  exact h.memory
  exact h.right
  exact h.cursor
  exact h.dim

theorem Finger.quiet (h : Finger t u x i) (f : Untouched x y 19 21) : Finger t u y i := by
  have := bounds t u
  exact h.keep (fun _ a=>f.same _ (by omega))

structure Wrote (t : Table) (u : Input F P) (x y : Ctrl F P) (i : Nat) : Prop where
  same : ∀ k, Apart t u i k → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  target : getWord t u y i=word x

theorem Wrote.keep (w : Wrote t u x y i) (h : Finger t u x i) : Finger t u y i :=
  h.keep (fun _ a=>w.same _ (a.elim (fun l=>apartLow (by omega)) (fun eq=>eq.symm ▸ apartHeader)))

theorem Wrote.elsewhere (w : Wrote t u x y i) (hi : i<64*u.n) (hj : j<64*u.n) (ne : j≠i) :
    getWord t u y j=getWord t u x j := by
  have := bounds t u
  unfold getWord
  rw [w.same _ (by unfold Apart;omega),w.same _ (by unfold Apart;omega),w.same _ (by unfold Apart;omega)]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem fetchRun (sc : Scalars P) (h : Finger t u x i) :
    ∃ y, Runs sc u fetch x y 3 ∧ Untouched x y 19 21 ∧ word y=getWord t u x i := by
  have := bounds t u
  let a := setI x 19 (x.index (extent t u+i))
  let b := setI a 20 (x.index (queueBase t u+i))
  let c := setI b 21 (x.index (queueBase t u+64*u.n+i))
  have r : a.index (a.index 10)=x.index (queueBase t u+i) := by
    change a.index (x.index 10)=_
    rw [h.left];exact set_ne _ _ (by omega)
  have f : b.index (b.index 14)=x.index (queueBase t u+64*u.n+i) := by
    change b.index (x.index 14)=_
    rw [h.right];unfold b a
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have run := straight sc u x [.get 19 12,.get 20 10,.get 21 14]
  have a1 : act sc x (.get 19 12)=a := by rw [act,h.memory]
  have a2 : act sc a (.get 20 10)=b := by rw [act,r]
  have a3 : act sc b (.get 21 14)=c := by rw [act,f]
  simp only [after,a1,a2,a3] at run
  refine ⟨c,run,⟨?_,rfl,rfl,rfl⟩,rfl⟩
  intro k hk
  unfold c b a
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]

theorem saveRun (sc : Scalars P) (h : Finger t u x i) (hi : i<64*u.n) :
    ∃ y, Runs sc u save x y 3 ∧ Wrote t u x y i := by
  have := bounds t u
  let a := setI x (extent t u+i) (x.index 19)
  let b := setI a (queueBase t u+i) (x.index 20)
  let c := setI b (queueBase t u+64*u.n+i) (x.index 21)
  have e1 : act sc x (.save 12 19)=a := by rw [act,h.memory]
  have e2 : act sc a (.save 10 20)=b := by
    rw [act];unfold b a
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),h.left]
  have e3 : act sc b (.save 14 21)=c := by
    rw [act];unfold c b a
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_ne _ _ (by omega),h.right]
  have run := straight sc u x [.save 12 19,.save 10 20,.save 14 21]
  simp only [after,e1,e2,e3] at run
  refine ⟨c,run,⟨?_,rfl,rfl,rfl,?_⟩⟩
  · intro k hk
    unfold c b a
    rw [set_ne _ _ hk.2.2,set_ne _ _ hk.2.1,set_ne _ _ hk.1]
  unfold getWord c b a word
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq,
    set_ne _ _ (by omega),set_eq,set_eq]

theorem nextRun (sc : Scalars P) (h : Finger t u x i) :
    ∃ y, Runs sc u nextWord x y 4 ∧ Untouched x y 10 15 ∧ Finger t u y (i+1) := by
  let y := after sc x [.inc 10,.inc 12,.inc 14,.inc 15]
  have keep : Untouched x y 10 15 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k hk
    simp only [y,after,act,key,if_neg (show k≠10 by omega),if_neg (show k≠12 by omega),
      if_neg (show k≠14 by omega),if_neg (show k≠15 by omega)]
  have := bounds t u
  refine ⟨y,straight sc u x [.inc 10,.inc 12,.inc 14,.inc 15],keep,⟨⟨h.zero,h.one,h.two,h.three⟩,?_,?_,?_,?_,
    (keep.same _ (by omega)).trans h.dim⟩⟩
  · exact (congrArg (·+1) h.left).trans (Nat.add_assoc _ _ _)
  · exact (congrArg (·+1) h.memory).trans (Nat.add_assoc _ _ _)
  · exact (congrArg (·+1) h.right).trans (Nat.add_assoc _ _ _)
  exact congrArg (·+1) h.cursor

#print axioms Wrote.elsewhere
#print axioms fetchRun
#print axioms saveRun
#print axioms nextRun
end PortRoster
