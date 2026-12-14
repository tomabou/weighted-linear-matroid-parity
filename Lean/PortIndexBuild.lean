import PortIndexNode
/-! Bottom-up height-bank builder from an ordered array. Start with
empty subtrees separated by one endpoint each. Each pass joins adjacent
subtrees across every other separator. A pass touches each live slot once
and the next list has half as many separators. -/
namespace PortIndexBuild
open Lean.Grind
open FiveScanIndex (Tree items join depth Good joined)
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

inductive Forest (V K : Type) where
  | endOf (t : Tree V K)
  | more (t : Tree V K) (x : V) (rest : Forest V K)

variable {V K : Type} [DecidableEq K]

def stack : List V → Forest V K
  | [] => .endOf .nil
  | x::xs => .more .nil x (stack xs)

def Forest.size : Forest V K → Nat
  | .endOf _ => 0
  | .more _ _ f => f.size+1

def Forest.height : Forest V K → Nat
  | .endOf t => depth t
  | .more a _ f => max (depth a) f.height

def Forest.content : Forest V K → List V
  | .endOf t => items t
  | .more a x f => items a ++ x::f.content

def Forest.Valid (f : V → K) : Forest V K → Prop
  | .endOf t => Good f t
  | .more a _ r => Good f a ∧ r.Valid f

def collapse (f : V → K) : Forest V K → Forest V K
  | .endOf t => .endOf t
  | .more a x (.endOf b) => .endOf (join f a x b)
  | .more a x (.more b y rest) => .more (join f a x b) y (collapse f rest)

theorem collapse_model (f : V → K) (r : Forest V K) (ok : r.Valid f) :
    (collapse f r).Valid f ∧ (collapse f r).content=r.content ∧
    (collapse f r).size=r.size/2 ∧ (collapse f r).height≤r.height+1 := by
  cases r with
  | endOf t => exact ⟨ok,rfl,by simp [collapse,Forest.size],by change depth t≤depth t+1;omega⟩
  | more a x r =>
    cases r with
    | endOf b =>
      obtain ⟨l,r⟩ := ok
      refine ⟨joined f x l r,?_,by simp [collapse,Forest.size],?_⟩
      · simp [collapse,Forest.content,join,items]
      · simp [collapse,Forest.height,join,depth]
    | more b y s =>
      obtain ⟨l,r,tail⟩ := ok
      obtain ⟨g,h,sz,dep⟩ := collapse_model f s tail
      refine ⟨⟨joined f x l r,g⟩,?_,?_,?_⟩
      · simp [collapse,Forest.content,join,items,h,List.append_assoc]
      · simp [collapse,Forest.size,sz]
        omega
      · simp only [collapse,Forest.height,join,depth]
        grind only [Nat.max_def]
termination_by structural r

theorem stack_model (f : V → K) (xs : List V) :
    (stack (K:=K) xs).Valid f ∧ (stack (K:=K) xs).content=xs ∧
      (stack (K:=K) xs).size=xs.length ∧ (stack (K:=K) xs).height=0 := by
  induction xs with
  | nil => exact ⟨trivial,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b,c,d⟩ := ih
    exact ⟨⟨trivial,a⟩,by simp [stack,Forest.content,items,b],
      by simp [stack,Forest.size,c],by simp [stack,Forest.height,depth,d]⟩

def finish (f : V → K) : Nat → Forest V K → Forest V K
  | 0,s => s
  | k+1,s => finish f k (collapse f s)

theorem do_passes (f : V → K) (d : Nat) (r : Forest V K) (ok : r.Valid f) :
    let q := finish f d r
    q.Valid f ∧ q.content=r.content ∧ q.height≤r.height+d ∧ q.size=r.size/2^d := by
  induction d generalizing r with
  | zero => simp [finish,ok]
  | succ d ih =>
    obtain ⟨wf,list,sz,dep⟩ := collapse_model f r ok
    obtain ⟨v,a,e,b⟩ := ih (collapse f r) wf
    refine ⟨v,a.trans list,by unfold finish;omega,?_⟩
    change (finish f d (collapse f r)).size=r.size/2^(d+1)
    rw [b,sz,Nat.div_div_eq_div_mul,Nat.pow_succ']
  
theorem bank (f : V → K) (xs : List V) :
    ∃ t, Good f t ∧ items t=xs ∧ depth t≤xs.length.log2+1 := by
  obtain ⟨valid,content,sz,dep⟩ := stack_model f xs
  let d := xs.length.log2+1
  let y := finish f d (stack xs)
  obtain ⟨q,e,hi,zero⟩ := do_passes f d (stack xs) valid
  have sz' : y.size=0 := by
    dsimp only [y] at *
    rw [zero,sz,Nat.div_eq_of_lt Nat.lt_log2_self]
  cases z : y with
  | endOf t =>
    refine ⟨t,?_,?_,?_⟩
    · change y.Valid f at q; rw [z] at q; exact q
    · change y.content=_ at e;rw [z] at e;exact e.trans content
    · change y.height≤_ at hi;rw [z,dep] at hi;simpa [Forest.height] using hi
  | more _ _ rest =>
    rw [z] at sz'
    change rest.size+1=0 at sz'
    omega

#print axioms collapse_model
#print axioms bank
end PortIndexBuild
