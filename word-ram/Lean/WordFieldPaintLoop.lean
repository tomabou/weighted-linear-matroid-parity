import WordFieldPaintCell
/-! A full sweep of dense physical slots. Inactive slots (including
recycled and retired labels) are explicitly rewritten too. Total cost
45N+3 before the return instruction. -/
namespace WordField.Painter
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {i j k n a b : Nat} 

variable {m : Mode} {N : Nat}

def cmd (m : Mode) : Cmd := block [.mov 11 27,.mov 12 30] ;;ₜ .loop 11 30 (body m)

structure Space (x : Tape F) (N : Nat) : Prop where
  low : 30<x.ix 27
  mid : x.ix 30=x.ix 27+N
  src : x.ix 16=x.ix 30+N

structure Progress (m : Mode) (x y : Tape F) (n : Nat) : Prop where
  keep : ∀ i,quiet i → (i<x.ix 27 ∨ x.ix 16≤i) → y.ix i=x.ix i
  same : y.mem=x.mem
  src : y.ix 16=x.ix 16+3*n
  dst₁ : y.ix 11=x.ix 27+n
  dst₂ : y.ix 12=x.ix 30+n
  value : ∀ i,i<n → (y.ix (x.ix 27+i),y.ix (x.ix 30+i))=record m x (x.ix 16+3*i)

theorem Progress.step (init : Space x N) (a : Progress m x y n) (l : n<N) :
    y.ix 11<y.ix 30 ∧ ∃ z,Runs (body m) y z 43 ∧ Progress m x z (n+1) := by
  have ⟨lo,mid,src⟩:=init
  have f:=a.dst₁
  have g:=a.dst₂
  have e:=a.src
  have pass:=a.keep 30 (by decide) (by omega)
  obtain ⟨z,r,h⟩:=one y m (by omega) (by omega) (by omega)
  refine ⟨by omega,z,r,?_,h.mem.trans a.same,by rw [h.advance];omega,
    by rw [h.left];omega,by rw [h.right];omega,?_⟩
  · intro i q u
    exact (h.ix _ q (by omega) (by omega)).trans (a.keep _ q u)
  intro i hi
  by_cases old : i<n
  · rw [h.ix _ (by unfold quiet kept;omega) (by omega) (by omega),
      h.ix _ (by unfold quiet kept;omega) (by omega) (by omega)]
    exact a.value _ old
  have same : i=n:=by omega
  subst i
  have v:=h.value
  rw [f,g,e] at v
  rw [v]
  unfold record
  rw [a.keep _ (by unfold quiet kept;omega) (by omega),
    a.keep _ (by unfold quiet kept;omega) (by omega),
    a.keep 1 (by decide) (by omega),a.keep 14 (by decide) (by omega),a.keep 15 (by decide) (by omega)]

theorem sweep (m : Mode) (ok : Space x N) :
    ∃ y, Runs (cmd m) x y (45*N+3) ∧ Progress m x y N := by
  let z:=after x [.mov 11 27,.mov 12 30]
  have start : Runs (block [.mov 11 27,.mov 12 30]) x z 2 := straight _ _
  have active : Progress m x z 0 := by
    refine ⟨?_,rfl,rfl,rfl,rfl,fun _ e=>False.elim (by omega)⟩
    intro i q _
    simp [z,after,act,setI,put,q.2.1,q.2.2.1]
  obtain ⟨t,p,a⟩:=iterate (i:=11) (j:=30) (k:=43) (n:=N) (body:=body m)
    (fun i y=>Progress m x y i) active (fun _ h _ a=>a.step ok h)
    (by
      intro y a
      rw [a.dst₁,a.keep 30 (by decide) (.inl ok.low),ok.mid]
      exact Nat.le_refl _)
  refine ⟨t,(start.seq p).mono ?_,a⟩
  rw [Nat.mul_comm N];omega

#print axioms sweep
end WordField.Painter
