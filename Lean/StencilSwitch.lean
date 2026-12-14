import StencilCode

/-!
A finite dispatch tree using only existing less-than loops, immediate
literals and the branch bodies. The runtime tag lives at index 17.
After a hit the tag becomes 7, so no later branch can execute. Index
18 holds a local immediate threshold; both are ordinary scratch.
-/
namespace StencilSwitch
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {n tag W : Nat} {post : Tape F → Prop} (f : Nat → Cmd)

structure Same (x y : Tape F) : Prop where
  fixed : ∀ k, k≠17 → k≠18 → y.ix k=x.ix k
  mem : y.mem=x.mem

omit [Field F] [DecidableEq F] in
theorem Same.refl (x : Tape F) : Same x x := ⟨fun _ _ _ => rfl,rfl⟩

omit [Field F] [DecidableEq F] in
theorem Same.trans (a : Same x y) (b : Same y z) : Same x z :=
  ⟨fun _ l h => (b.fixed _ l h).trans (a.fixed _ l h),b.mem.trans a.mem⟩

def mark := block [.set 17 7,.set 18 0]
def test (tag : Nat) := .atom (.set 18 (tag+1)) ;;ₜ .loop 17 18 (f tag ;;ₜ mark)
def select (f : Nat → Cmd) : Nat → Cmd
  | 0 => .skip
  | n+1 => select f n ;;ₜ test f n

theorem skip (lt : tag<x.ix 17) :
    ∃ y, Runs (test f tag) x y 2 ∧ Same x y ∧ y.ix 17=x.ix 17 := by
  let y := act x (.set 18 (tag+1))
  have stop : y.ix 18≤y.ix 17 := lt
  refine ⟨y,⟨_,.seq (.atom _ _) (.stop stop),Nat.le_refl _⟩,⟨?_,rfl⟩,rfl⟩
  intro k _ n
  simp [y,act,setI,put,n]

theorem earlier (lt : n≤x.ix 17) :
    ∃ y, Runs (select f n) x y (2*n) ∧ Same x y ∧ y.ix 17=x.ix 17 := by
  induction n with
  | zero => exact ⟨x,⟨_,.skip _,by simp⟩,Same.refl _,rfl⟩
  | succ n ih =>
    obtain ⟨a,g,p,k⟩ := ih (by omega)
    obtain ⟨y,h,q,l⟩ := skip f (x:=a) (tag:=n) (by omega)
    exact ⟨y,(g.seq h).mono (by omega),p.trans q,l.trans k⟩

theorem hit (eq : x.ix 17=tag)
    (serve : ∀ y, Same x y → ∃ z, Runs (f tag) y z W ∧ post z)
    (keep : ∀ a b, Same a b → post a → post b) :
    ∃ y, Runs (test f tag) x y (W+6) ∧ post y ∧ y.ix 17=7 := by
  let a := act x (.set 18 (tag+1))
  have p : Same x a := by
    refine ⟨?_,rfl⟩
    intro k _ n
    simp [a,act,setI,put,n]
  have go : a.ix 17<a.ix 18 := Nat.lt_succ_of_le (Nat.le_of_eq eq)
  obtain ⟨z,⟨m,g,k⟩,s⟩ := serve a p
  let y := after z [.set 17 7,.set 18 0]
  have h : Eval mark z y 2 := .seq (.atom _ _) (.seq (.atom _ _) (.skip _))
  have q : Same z y := by
    refine ⟨?_,rfl⟩
    intro i l r
    simp [y,after,act,setI,put,l,r]
  have stop : y.ix 18≤y.ix 17 := by change 0≤7;decide
  exact ⟨y,⟨_,.seq (.atom _ _) (.again go (g.seq h) (.stop stop)),by omega⟩,keep z y q s,rfl⟩

theorem run (bound : n≤7) (lt : tag<n) (eq : x.ix 17=tag)
    (serve : ∀ y, Same x y → ∃ z, Runs (f tag) y z W ∧ post z)
    (keep : ∀ a b, Same a b → post a → post b) :
    ∃ y, Runs (select f n) x y (W+2*n+4) ∧ post y ∧ y.ix 17=7 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : tag=n
    · subst n
      obtain ⟨a,g,p,k⟩ := earlier f (Nat.le_of_eq eq.symm)
      obtain ⟨y,h,l,r⟩ := hit f (k.trans eq) (fun _ q => serve _ (p.trans q)) keep
      exact ⟨y,(g.seq h).mono (by omega),l,r⟩
    obtain ⟨a,g,l,r⟩ := ih (by omega) (by omega)
    obtain ⟨y,h,q,s⟩ := skip f (x:=a) (tag:=n) (by omega)
    exact ⟨y,(g.seq h).mono (by omega),keep a y q l,s.trans r⟩

#print axioms skip
#print axioms hit
#print axioms run
end StencilSwitch
