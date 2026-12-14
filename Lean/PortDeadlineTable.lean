import PortDeadlinePairs

/-! One real linear pass creates the immutable upward descriptors for a
complete binary heap. The mutable node addresses are breadth first, rooted at
R; the descriptor addresses are breadth first, rooted at D and spaced by 4.
The bootstrap performs no multiplication, no division and no ghost reads. -/
namespace PortDeadlineTable
open Lean.Grind PortChart ParityCode ParityMachine PortDeadlinePack
open PortDeadlineWalk (Job words)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

def head : List Atom := [.mov 64 59]
def program : Cmd := PortDeadlinePack.program ;;ₚ block head ;;ₚ PortDeadlinePairs.loop

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Ready (x : Ctrl F P) (D R g : Nat) : Prop where
  start : x.index 60=D
  copy : x.index 59=D
  base : x.index 61=R
  left : x.index 62=R+1
  right : x.index 63=R+2
  end' : x.index 66=D+4+8*g
  zero : x.index 64=0

def job (D R j : Nat) : Job :=
  ⟨R+j,R+2*j+1,R+2*j+2,if j=0 then 0 else D+4*((j-1)/2)⟩

theorem runComplete {D R g : Nat} (h : Ready x D R g) (low : 100≤D) :
    ∃ y, Runs sc u program x y (40*g+19) ∧
      (∀ j<2*g+1, words y (D+4*j)=job D R j) ∧
      (∀ i, 100≤i → (i<D ∨ D+4+8*g≤i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, 70≤i → i<100 → y.index i=x.index i) ∧ (∀ i, i<60 → y.index i=x.index i) := by
  obtain ⟨a,lead,root,start,dst,left,right,_,end',old,val,field,res,reg⟩ :=
    packed (sc:=sc) (u:=u) (by rw [h.start]; exact low)
  let b := after sc a head
  have eq (i : Nat) (ne : i≠64) : b.index i=a.index i := by simp [b,head,after,act,setI,put,ne]
  have start' : b.index 60=D+4 := by rw [eq _ (by decide),start,h.start]
  have end'' : b.index 66=D+4+8*g := by rw [eq _ (by decide),end',h.end']
  have up : b.index 64=D := by
    change (setI a 64 (a.index 59)).index 64=D
    simpa [setI,put,h.copy] using reg 59 (.inl (by decide))
  obtain ⟨y,tail,_,records,keep,vy,fy,ay,scratch,prefixKeep⟩ := PortDeadlinePairs.loopsComplete (sc:=sc) (u:=u)
    (x:=b) (by rw [start'];omega) (by rw [start',end''])
  have v : b.value=a.value := rfl
  have f : b.field=a.field := rfl
  have r : b.result=a.result := rfl
  refine ⟨y,(lead.seq ((straight _ _ _ _).seq tail)).mono (by simp [head];omega),
    ?_,?_,vy.trans (v.trans val),fy.trans (f.trans field),ay.trans (r.trans res),?_,?_⟩
  · intro j hj
    cases j with
    | zero =>
      have point (k : Nat) (short : k<4) :
          y.index (D+k)=a.index (D+k) := by
        rw [keep _ (by omega) (.inl (by rw [start'];omega)),eq _ (by omega)]
      have words' : words y D=words a D := by
        unfold words
        have e := point 0 (by decide)
        simp at e
        rw [e,point 1 (by decide),point 2 (by decide),point 3 (by decide)]
      rw [h.start,h.base,h.left,h.right,h.zero] at root
      simpa [job] using words'.trans root
    | succ j =>
      have q : j/2<g := by omega
      have i : j%2<2 := Nat.mod_lt _ (by decide)
      have rel := Nat.mod_add_div j 2
      have e := records (j/2) (j%2) q i
      rw [start',eq 61 (by decide),eq 62 (by decide),eq 63 (by decide),up,
        dst,left,right,h.base,h.left,h.right] at e
      have p : D+4+8*(j/2)+4*(j%2)=D+4*(j+1) := by omega
      rw [p] at e
      rw [e]
      simp only [job,Nat.succ_ne_zero,Nat.add_sub_cancel]
      congr 1 <;> omega
  · intro i hi outside
    rw [keep _ hi (by rw [start',end''];omega),eq _ (by omega),
      old _ hi (by rw [h.start];omega)]
  · intro i lo hi
    exact (scratch i lo hi).trans ((eq i (by omega)).trans (reg i (.inr (by omega))))

  · intro i lt
    exact (prefixKeep i lt).trans ((eq i (by omega)).trans (reg i (.inl lt)))

theorem runWithFrame {D R g : Nat} (h : Ready x D R g) (low : 100≤D) :
    ∃ y, Runs sc u program x y (40*g+19) ∧
      (∀ j<2*g+1, words y (D+4*j)=job D R j) ∧
      (∀ i, 100≤i → (i<D ∨ D+4+8*g≤i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, 70≤i → i<100 → y.index i=x.index i) := by
  obtain ⟨y,r,table,frame,v,f,a,work,_⟩ := runComplete (sc:=sc) (u:=u) h low
  exact ⟨y,r,table,frame,v,f,a,work⟩

theorem run {D R g : Nat} (h : Ready x D R g) (low : 100≤D) :
    ∃ y, Runs sc u program x y (40*g+19) ∧
      (∀ j<2*g+1, words y (D+4*j)=job D R j) ∧
      (∀ i, 100≤i → (i<D ∨ D+4+8*g≤i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨y,r,table,frame,v,f,a,_⟩ := runWithFrame (sc:=sc) (u:=u) h low
  exact ⟨y,r,table,frame,v,f,a⟩

#print axioms runComplete
#print axioms runWithFrame
#print axioms run
end PortDeadlineTable
