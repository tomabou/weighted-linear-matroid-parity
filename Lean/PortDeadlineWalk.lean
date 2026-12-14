import PortDeadlineMerge

/-! A fixed controller repairs a chain of tournament nodes. The immutable
four-word descriptors supply destination, left child, right child and parent
descriptor. The cursor is advanced in the controller and local merge reads
the current tape, including prior updates on the same chain. -/
namespace PortDeadlineWalk
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
open Lean.Grind PortChart ParityCode ParityMachine
open PortDeadlineTree (choose)
open PortDeadlineMerge (cell)

structure Job where
  dst : Nat
  left : Nat
  right : Nat
  next : Nat

def load : List Atom :=
  [.mov 73 74,.get 76 73,.inc 73,.get 77 73,.inc 73,.get 78 73,.inc 73,.get 74 73]

def step : Cmd := block load ;;ₚ PortDeadlineMerge.program
def loop : Cmd := PortChart.loop (.le 74 75) step

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def words (x : Ctrl F P) (p : Nat) : Job :=
  ⟨x.index p,x.index (p+1),x.index (p+2),x.index (p+3)⟩

def update (x : Ctrl F P) (j : Job) (i : Nat) :=
  if i=j.dst then PortDeadlineMerge.id (choose (cell x j.left) (cell x j.right)) else x.index i

structure Loaded (x y : Ctrl F P) (j : Job) : Prop where
  dst : y.index 76=j.dst
  left : y.index 77=j.left
  right : y.index 78=j.right
  next : y.index 74=j.next
  zero : y.index 75=x.index 75
  vals : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result
  keep : ∀ i, i<73 ∨ 78<i → y.index i=x.index i

theorem loaded (base : 100≤x.index 74) :
    Loaded x (after sc x load) (words x (x.index 74)) := by
  have neq (k j : Nat) (small : j<100) : x.index 74+k≠j := by omega
  have neq₀ (j : Nat) (small : j<100) : x.index 74≠j := by omega
  have h1 : x.index 74+1+1=x.index 74+2 := by omega
  have h2 : x.index 74+1+1+1=x.index 74+3 := by omega
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
  all_goals try intro i hi
  all_goals simp [load,after,act,setI,put,words,h1,h2,neq₀ 73 (by decide),
    neq _ 73 (by decide),neq _ 76 (by decide),neq _ 77 (by decide),neq _ 78 (by decide)]
  all_goals have h73 : i≠73 := by omega
  all_goals have h74 : i≠74 := by omega
  all_goals have h76 : i≠76 := by omega
  all_goals have h77 : i≠77 := by omega
  all_goals have h78 : i≠78 := by omega
  all_goals simp [h73,h74,h76,h77,h78]

structure Snapshot (x y : Ctrl F P) (j : Job) : Prop where
  next : y.index 74=j.next
  zero : y.index 75=0
  vals : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result
  out : ∀ i, i<73 ∨ 82<i → y.index i=update x j i

theorem oneRun {j : Job} (base : 100≤x.index 74) (spec : words x (x.index 74)=j)
    (dd : 100≤j.dst) (dl : 100≤j.left) (dr : 100≤j.right) :
    ∃ y, Runs sc u step x y 26 ∧ Snapshot x y j := by
  let a := after sc x load
  have h : Loaded x a j := spec ▸ loaded base
  obtain ⟨y,t,v,f,r,z,out⟩ := PortDeadlineMerge.physical (sc:=sc) (u:=u) (x:=a)
    (by rw [h.left]; exact dl) (by rw [h.right]; exact dr)
  have zd : 100≤a.index 76 := by rw [h.dst]; exact dd
  have ne : (74:Nat)≠a.index 76 := by omega
  have cursor := out 74 (.inl (by decide))
  rw [ite_eq_right ne,h.next] at cursor
  refine ⟨y,(straight sc u x load).seq t,⟨cursor,z zd,v.trans h.vals,f.trans h.field,r.trans h.result,?_⟩⟩
  intro i hi
  have eq := out i (hi.imp (fun h => by omega) id)
  have l : cell a (a.index 77)=cell x j.left := by
    rw [h.left]
    simp [cell,PortDeadlineMerge.key,h.keep j.left (.inr (by omega)),h.vals]
  have r : cell a (a.index 78)=cell x j.right := by
    rw [h.right]
    simp [cell,PortDeadlineMerge.key,h.keep j.right (.inr (by omega)),h.vals]
  rw [l,r,h.dst,h.keep i (hi.imp id (fun h => by omega))] at eq
  exact eq

/-! A region carries descriptors and a disjoint region carries mutable
winner words. The caller supplies its initial contents, not a command list:
one fixed loop executes all jobs on the actual updated tape. -/
def Chain (x : Ctrl F P) (cutoff : Nat) : Nat → List Job → Prop
  | p, [] => p=0
  | p, j::js => cutoff≤p ∧ words x p=j ∧
      100≤j.dst ∧ j.dst<cutoff ∧ 100≤j.left ∧ 100≤j.right ∧ Chain x cutoff j.next js

theorem Chain.agrees {a b : Ctrl F P} {cutoff p : Nat} {js : List Job}
    (h : Chain a cutoff p js) (same : ∀ i≥cutoff, a.index i=b.index i) :
    Chain b cutoff p js := by
  induction js generalizing p with
  | nil => exact h
  | cons j js ih =>
    obtain ⟨pos,jj,d1,d2,l,r,rest⟩ := h
    have rwWords : words a p = words b p := by
      simp [words,same p pos,same (p+1) (by omega),same (p+2) (by omega),same (p+3) (by omega)]
    exact ⟨pos,rwWords ▸ jj,d1,d2,l,r,ih rest⟩

inductive Trace (cutoff : Nat) : Ctrl F P → List Job → Ctrl F P → Prop where
  | stop (a : Ctrl F P) : Trace cutoff a [] a
  | go {a b c : Ctrl F P} {j : Job} {js : List Job} :
    Snapshot a b j → Trace cutoff b js c → Trace cutoff a (j::js) c

theorem runs {cutoff : Nat} (sep : 100≤cutoff) {js : List Job}
    (zero : x.index 75=0) (h : Chain x cutoff (x.index 74) js) :
    ∃ y, Runs sc u loop x y (28*js.length+1) ∧ y.index 74=0 ∧ Trace cutoff x js y := by
  induction js generalizing x with
  | nil =>
    have done : x.index 74=0 := h
    exact ⟨x,Runs.stop _ _ (d:=.le 74 75) (by simp [test,done,zero]) step,done,.stop x⟩
  | cons j js ih =>
    obtain ⟨pos,jj,d1,d2,l,r,rest⟩ := h
    obtain ⟨a,ra,snap⟩ := oneRun (sc:=sc) (u:=u) (Nat.le_trans sep pos) jj d1 l r
    have go : ¬test x (.le 74 75) := by change ¬x.index 74 ≤ x.index 75; omega
    have keep (i : Nat) (hi : cutoff≤i) : x.index i=a.index i := by
      rw [snap.out i (.inr (by omega))]
      have ne : i≠j.dst := by omega
      simp [update,ne]
    have tail := rest.agrees keep
    rw [←snap.next] at tail
    obtain ⟨y,ry,done,trace⟩ := ih snap.zero tail
    refine ⟨y,(Runs.again go ra ry).mono ?_,done,.go snap trace⟩
    simp [Nat.mul_add]
    omega

#print axioms oneRun
#print axioms runs
end PortDeadlineWalk
