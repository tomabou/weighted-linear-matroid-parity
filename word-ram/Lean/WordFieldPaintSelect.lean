import WordFieldProduce
/-! Boolean lane generation from the same physical headers used in
sender lookup. Each conditional overwrite is a bounded while with
at most one iteration; its branch is an ordinary index comparison. -/
namespace WordField.Painter
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {i j k n a b : Nat} 

abbrev Pair := Nat × Nat
def data (x : Tape F) : Pair := (x.ix 7,x.ix 8)
abbrev kept (i : Nat) := i≠7 ∧ i≠8 ∧ i≠19 ∧ i≠20
structure Fixed (x y : Tape F) : Prop where
  ix : ∀ i, kept i → y.ix i=x.ix i
  mem : y.mem=x.mem

theorem Fixed.trans (h : Fixed x y) (g : Fixed y z) : Fixed x z :=
  ⟨fun i m=>(g.ix i m).trans (h.ix i m),g.mem.trans h.mem⟩

def assign (p : Pair) := [Atom.set 7 p.1,.set 8 p.2]
def test (i j : Nat) (p : Pair) : Cmd :=
  block [.mov 19 i,.mov 20 j] ;;ₜ .loop 19 20 (block (.mov 19 20::assign p))

theorem testRun (x : Tape F) (_a : kept i) (b : kept j) (p : Pair) :
    ∃ y, Runs (test i j p) x y 8 ∧ Fixed x y ∧
      data y=if x.ix i<x.ix j then p else data x := by
  let w:=after x [.mov 19 i,.mov 20 j]
  have first : Runs (block [.mov 19 i,.mov 20 j]) x w 2:=straight _ _
  have eq : w.ix 20=x.ix j := by simp [w,after,act,setI,put,b.2.2.1]
  have fix : Fixed x w:=by
    refine ⟨?_,rfl⟩
    rintro i ⟨_,_,c,d⟩;simp [w,after,act,setI,put,c,d]
  have id : w.ix 19=x.ix i:=rfl
  by_cases h : x.ix i<x.ix j
  · let y:=after w (.mov 19 20::assign p)
    have second : Runs (block (.mov 19 20::assign p)) w y 3:=straight _ _
    obtain ⟨c,go,le⟩:=second
    have endAt : y.ix 20≤y.ix 19:=Nat.le_refl _
    refine ⟨y,first.seq (n:=6) ⟨_,.again (by rw [id,eq];exact h) go (.stop endAt),by omega⟩,
      fix.trans ⟨?_,rfl⟩,?_⟩
    · rintro k ⟨r,s,u,_⟩;simp [y,assign,after,act,setI,put,r,s,u]
    rw [ite_eq_left h];rfl
  refine ⟨w,first.seq (n:=6) ⟨_,.stop (by rw [eq,id];omega),by decide⟩,fix,?_⟩
  rw [ite_eq_right h];rfl

structure Mode where
  named : Bool
  base : Pair
  hit : Pair
  stale : Pair

def key (m : Mode) := if m.named then 18 else 17
theorem keyOK (m : Mode) : kept (key m) := by unfold key;split <;> decide

def choose (m : Mode) (slot item cap limit tgt : Nat) : Pair :=
  if cap<slot then m.stale else if slot<limit ∧ (if m.named then slot else item)=tgt then m.hit else m.base

def select (m : Mode) : Cmd :=
  block (assign m.base) ;;ₜ test 18 14 m.hit ;;ₜ test (key m) 15 m.base ;;ₜ
  test 15 (key m) m.base ;;ₜ test 1 18 m.stale

theorem selected (x : Tape F) (m : Mode) :
    ∃ y, Runs (select m) x y 34 ∧ Fixed x y ∧
      data y=choose m (x.ix 18) (x.ix 17) (x.ix 1) (x.ix 14) (x.ix 15) := by
  let s:=after x (assign m.base)
  have seed : Runs (block (assign m.base)) x s 2:=straight _ _
  have init : Fixed x s:=by
    refine ⟨?_,rfl⟩
    rintro k ⟨a,b,_,_⟩;simp [s,assign,after,act,setI,put,a,b]
  obtain ⟨v,g,f,h⟩:=testRun s (i:=18) (j:=14) (by decide) (by decide) m.hit
  obtain ⟨w,g',f',h'⟩:=testRun v (j:=15) (keyOK m) (by decide) m.base
  obtain ⟨z,g'',f'',h''⟩:=testRun w (i:=15) (by decide) (keyOK m) m.base
  obtain ⟨y,q,e,last⟩:=testRun z (i:=1) (j:=18) (by decide) (by decide) m.stale
  have first:=init.trans f
  have second:=first.trans f'
  have third:=second.trans f''
  refine ⟨y,seed.seq (g.seq (g'.seq (g''.seq q))),third.trans e,?_⟩
  have a : x.ix (key m)=if m.named then x.ix 18 else x.ix 17 := by unfold key;split <;> rfl
  rw [last,h'',h',h,third.ix 1 (by decide),third.ix 18 (by decide),
    second.ix 15 (by decide),second.ix _ (keyOK m),first.ix 15 (by decide),
    first.ix _ (keyOK m),init.ix 18 (by decide),init.ix 14 (by decide),
    show data s=m.base from rfl,a,choose]
  grind

#print axioms selected
end WordField.Painter
