import WordGaugeHeader
/-! Direct physical names in the first phase permit a sequential scatter.
Every live endpoint has an identity pointer; even unused labels have an
explicitly installed N+1 sentinel, independent of the starting contents. -/
namespace WordRAM.FieldCPU.Gauss
open Lean.Grind StencilCode
open WordRAM.Native.Pane (address)
open RollCode (Tape setI setF)
open ParityMachine (put)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7600
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {X Y Z : Tape F}
  {D N L i j k r m : Nat}

def spare (r : Nat) := r<24 ∨ 27<r
def outside (D N r : Nat) := r<D+11*N ∨ D+15*N≤r
def fill (L N i : Nat) := if i<L then i else N+1

structure Mark (D N L k : Nat) (X Y : Tape F) : Prop where
  keep : ∀ r,spare r → outside D N r → Y.ix r=X.ix r
  same : Y.mem=X.mem
  cnt : Y.ix 24=k
  ptr : Y.ix 25=address D N k
  dst : Y.ix 26=Native.Pane.key D N k
  max : Y.ix 27=N+1
  tag : ∀ i<k,Y.ix (address D N i+2)=fill L N i
  map : ∀ i<k,Y.ix (Native.Pane.key D N i)=address D N i

def cell (r : Nat) : List Atom :=
 [.save 26 25,.inc 25,.inc 25,.save 25 r,.inc 25,.inc 26,.inc 24]

theorem step (h : Mark D N L i X Y) (lo : 42≤D+11*N) (hi : i<N)
    (read : Y.ix r=fill L N i) (ok : r=24 ∨ r=27) :
    Mark D N L (i+1) X (after Y (cell r)) := by
  have dst : 42≤Y.ix 26 := by rw [h.dst];unfold Native.Pane.key;omega
  have ptr : 42≤Y.ix 25 := by rw [h.ptr];unfold address;omega
  have cp:=h.ptr
  have cd:=h.dst
  have cc:=h.cnt
  have cm:=h.max
  have eq (j : Nat) (v : spare j) :
      (after Y (cell r)).ix j =
        if j=address D N i+2 then fill L N i
        else if j=Native.Pane.key D N i then address D N i else Y.ix j := by
    rcases ok with rfl|rfl <;>
      simp only [cell,after,act,setI,ParityMachine.put] <;>
      unfold spare at v <;> grind
  refine ⟨?_,h.same,?_,?_,?_,?_,?_,?_⟩
  · intro j v w
    rw [eq j v,ite_eq_right,ite_eq_right,h.keep j v w] <;> unfold outside at w <;>
      simp only [address,Native.Pane.key] <;> omega
  · simp only [cell,after,act,setI,ParityMachine.put];grind
  · simp only [cell,after,act,setI,ParityMachine.put];have := h.ptr;unfold address at *;grind
  · simp only [cell,after,act,setI,ParityMachine.put];have := h.dst;unfold Native.Pane.key at *;grind
  · simp only [cell,after,act,setI,ParityMachine.put];grind
  · intro j hj
    rw [eq _ (by unfold spare address;omega)]
    by_cases e : j=i
    · subst j;simp
    rw [ite_eq_right (by unfold address;omega),ite_eq_right (by unfold address Native.Pane.key;omega)]
    exact h.tag j (by omega)
  intro j hj
  rw [eq _ (by unfold spare Native.Pane.key;omega),ite_eq_right (by unfold address Native.Pane.key;omega)]
  by_cases e : j=i
  · subst j;simp
  rw [ite_eq_right (by unfold Native.Pane.key;omega)]
  exact h.map j (by omega)

def init : List Atom :=
  [.set 24 0,.mov 25 10,.mov 26 12,.mov 27 1,.inc 27]
def scatter := block init ;;ₜ .loop 24 23 (block (cell 24)) ;;ₜ .loop 24 1 (block (cell 27))

theorem scatterRun (lo : 42≤D+11*N) (size : X.ix 1=N) (addr : X.ix 10=D+11*N)
    (place : X.ix 12=D+14*N) (len : X.ix 23=L) (bd : L≤N) :
    ∃ Y, Runs scatter X Y (9*N+7) ∧ Mark D N L N X Y := by
  have seed : Mark D N L 0 X (after X init) := by
    refine ⟨?_,rfl,rfl,?_,?_,congrArg Nat.succ size,fun _ m=>by omega,fun _ m=>by omega⟩
    · intro j h _
      simp only [init,after,act,setI,ParityMachine.put];unfold spare at h;grind
    · exact addr
    · exact place
  obtain ⟨Z,ev,h⟩:=iterate (i:=24) (j:=23) (body:=block (cell 24)) (n:=L) (k:=7)
    (fun i Y=>Mark D N L i X Y) seed (by
      intro i hi Y h
      refine ⟨?_,_,straight Y _,step h lo (by omega) ?_ (Or.inl rfl)⟩
      · rw [h.cnt,h.keep _ (by unfold spare;decide) (by unfold outside;omega),len];exact hi
      rw [h.cnt,fill,ite_eq_left hi]) (by
      intro Y h;rw [h.cnt,h.keep _ (by unfold spare;decide) (by unfold outside;omega),len];exact Nat.le_refl _)
  obtain ⟨Y,ev',f⟩:=iterate (i:=24) (j:=1) (body:=block (cell 27)) (n:=N-L) (k:=7)
    (fun i Y=>Mark D N L (L+i) X Y) h (by
      intro i hi Y h
      refine ⟨?_,_,straight Y _,step (i:=L+i) h lo (by omega) ?_ (Or.inr rfl)⟩
      · rw [h.cnt,h.keep _ (by unfold spare;decide) (by unfold outside;omega),size];omega
      rw [h.max,fill,ite_eq_right (by omega)]) (by
      intro Y h;rw [h.cnt,h.keep _ (by unfold spare;decide) (by unfold outside;omega),size];omega)
  rw [Nat.add_sub_of_le bd] at f
  exact ⟨_,((straight X init).seq (ev.seq ev')).mono (by change 5+_≤_;omega),f⟩

#print axioms scatterRun
end WordRAM.FieldCPU.Gauss
