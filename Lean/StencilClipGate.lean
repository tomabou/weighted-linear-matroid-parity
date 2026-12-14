import StencilPivotBuild
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A numerical coefficient and its Boolean inside-mask are read from
distinct physical tapes. The store either remains as written or is
overwritten with zero by a bounded WHILE, with no mask oracle. -/
namespace StencilClipGate
open Lean.Grind StencilCode StencilPivotScalar ParityMachine
open RollCode (Tape setI setF)
variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {right : Bool}

def clear : Cmd :=
  .atom (.mov 10 11) ;;ₜ .part (.atom .zero) ;;ₜ .part (.atom (.store 25 0))

def gate (right : Bool) : Cmd :=
  block [.get 10 26,.set 11 right.toNat] ;;ₜ
    (if right then .loop 10 11 clear else .loop 11 10 clear)

def cmd (right : Bool) : Cmd := write right ;;ₜ gate right

def mask (right inside : Bool) (v inv : F) : F :=
  if inside=right then raw right v inv else 0

structure Finished (x y : Tape F) (addr : Nat) (v : F) : Prop where
  fixed : ∀ k, k≠10 → k≠11 → y.ix k=x.ix k
  far : ∀ k, 3≤k → k≠addr → y.mem k=x.mem k
  value : y.mem addr=v

theorem zero (x : Tape F) :
    ∃ y, Eval clear x y 3 ∧ Finished x y (x.ix 25) 0 ∧ y.ix 10=y.ix 11 := by
  refine ⟨_,.seq (.atom _ _) (.seq (.part (.atom _ _)) (.part (.atom _ _))),
    ⟨?_,?_,?_⟩,?_⟩
  · intro k a b
    simp [act,RollCode.act,setI,setF,put,a]
  · intro k a b
    simp [act,RollCode.act,setI,setF,put,b,show k≠0 by omega]
  · simp [act,RollCode.act,setI,setF,put]
    grind
  rfl

theorem use (right : Bool) (x : Tape F) (inside : Bool)
    (tag : x.ix (x.ix 26)=inside.toNat) :
    ∃ y, Runs (gate right) x y 8 ∧
      Finished x y (x.ix 25) (if inside=right then x.mem (x.ix 25) else 0) := by
  let w := after x [.get 10 26,.set 11 right.toNat]
  have run : Runs (block [.get 10 26,.set 11 right.toNat]) x w 2 := straight x _
  have a : w.ix 10=inside.toNat := tag
  have b : w.ix 11=right.toNat := rfl
  have mid : w.ix 25=x.ix 25 := rfl
  have fixed (k : Nat) (l : k≠10) (m : k≠11) : w.ix k=x.ix k := by
    simp [w,after,act,setI,put,l,m]
  by_cases eq : inside=right
  · rw [if_pos eq]
    refine ⟨w,Runs.seq (n:=6) run ?_,fixed,fun _ _ _=>rfl,rfl⟩
    have p : w.ix 10=w.ix 11 := by rw [a,b,eq]
    split
    · exact ⟨_,.stop (Nat.le_of_eq p.symm),by decide⟩
    exact ⟨_,.stop (Nat.le_of_eq p),by decide⟩
  rw [if_neg eq]
  obtain ⟨y,e,m,q⟩ := zero w
  refine ⟨y,Runs.seq (n:=6) run ?_,⟨fun k p r=>(m.fixed k p r).trans (fixed k p r),
    fun k g r=>m.far k g r,m.value⟩⟩
  cases right <;> cases inside <;> first | contradiction | skip
  · exact ⟨_,.again (by change w.ix 11<w.ix 10;rw [a,b];decide) e
      (.stop (Nat.le_of_eq q)),by decide⟩
  exact ⟨_,.again (by change w.ix 10<w.ix 11;rw [a,b];decide) e
    (.stop (Nat.le_of_eq q.symm)),by decide⟩

theorem writeMasked (right : Bool) (x : Tape F) (inside : Bool)
    (tag : x.ix (x.ix 26)=inside.toNat) (stable : 27≤x.ix 26) :
    ∃ y, Runs (cmd right) x y 11 ∧
      Finished x y (x.ix 25) (mask right inside (x.mem 1) (x.mem (x.ix 2))) := by
  obtain ⟨z,g,h⟩ := StencilPivotScalar.store right x
  have a : z.ix (z.ix 26)=inside.toNat := by
    rw [h.fixed 26 (by decide),h.fixed _ (by omega),tag]
  obtain ⟨y,e,m⟩ := use right z inside a
  have u := h.fixed 25 (by decide)
  rw [u] at m
  exact ⟨y,g.seq e,fun k p q=>(m.fixed k p q).trans (h.fixed k p),
    fun k p q=>(m.far k p q).trans (h.far k p q),by rw [m.value,h.value];rfl⟩

#print axioms zero
#print axioms writeMasked
end StencilClipGate
