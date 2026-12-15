import Std

/-! Dual laminar linear passes. Each axis marker is either a selected
old raw price or zero, each cut carries q. Joining adds one postorder
value, entering adds one preorder value. Output shape is the same
tree; flattened lists below are verification views, not concatenations
charged at unit price. -/
namespace WordTree
open Lean.Grind
set_option maxHeartbeats 1700000
inductive Tree where
  | leaf (i : Nat)
  | wrap (k : Nat) (t : Tree)
  | join (l r : Tree)

inductive Out (P : Type) where
  | leaf (i : Nat) (prefixValue : P)
  | wrap (k : Nat) (total : P) (t : Out P)
  | join (l r : Out P)

variable {P : Type} [IntModule P]
def leaves : Tree → List Nat
  | .leaf i => [i]
  | .wrap _ t => leaves t
  | .join l r => leaves l ++ leaves r
def names : Tree → List Nat
  | .leaf _ => []
  | .wrap k t => k :: names t
  | .join l r => names l ++ names r

structure Pass (P : Type) where
  value : P
  out : Out P
  cost : Nat

def run (p q : Nat → P) : Tree → P → Pass P
  | .leaf i,h => ⟨p i,.leaf i h,0⟩
  | .wrap k t,h =>
    let c := run p q t (h+q k)
    ⟨c.value,.wrap k c.value c.out,c.cost+1⟩
  | .join l r,h =>
    let a := run p q l h
    let b := run p q r h
    ⟨a.value+b.value,.join a.out b.out,a.cost+b.cost+1⟩

def outs : Out P → List (Nat × P)
  | .leaf _ _ => []
  | .wrap k v t => (k,v) :: outs t
  | .join l r => outs l ++ outs r
def depths : Out P → List (Nat × P)
  | .leaf i v => [(i,v)]
  | .wrap _ _ t => depths t
  | .join l r => depths l ++ depths r

def families : Tree → List (Nat × List Nat)
  | .leaf _ => []
  | .wrap k t => (k,leaves t) :: families t
  | .join l r => families l ++ families r

def chain : Tree → List (Nat × List Nat)
  | .leaf i => [(i,[])]
  | .wrap k t => (chain t).map fun a => (a.1,k::a.2)
  | .join l r => chain l ++ chain r

theorem cost (p q : Nat → P) (t : Tree) (h : P) :
    (run p q t h).cost + 1 = (leaves t).length+(names t).length := by
  induction t generalizing h with
  | leaf => rfl
  | wrap k t ih =>
    have e := ih (h+q k)
    simp only [run,leaves,names,List.length_cons];omega
  | join l r a b =>
    have e := a h
    have f := b h
    simp only [run,leaves,names,List.length_append]
    omega

theorem app (l r : List P) : (l++r).sum=l.sum+r.sum := by
  induction l with
  | nil => simp only [List.nil_append,List.sum_nil];grind
  | cons x l ih => simp only [List.cons_append,List.sum_cons,ih];grind

theorem value (p q : Nat → P) (t : Tree) (h : P) :
    (run p q t h).value=((leaves t).map p).sum := by
  induction t generalizing h with
  | leaf i => simp [run,leaves] <;> grind
  | wrap k t ih => exact ih (h+q k)
  | join l r a b =>
    simp only [run,leaves,List.map_append,app,a,b]

theorem roots (p q : Nat → P) (t : Tree) (h : P) :
    outs (run p q t h).out =
      (families t).map fun e => (e.1, (e.2.map p).sum) := by
  induction t generalizing h with
  | leaf i => rfl
  | wrap k t ih => simp only [run,outs,families,List.map_cons,ih,value]
  | join l r a b => simp only [run,outs,families,List.map_append,a,b]

theorem pre (p q : Nat → P) (t : Tree) (h : P) :
    depths (run p q t h).out =
      (chain t).map fun e => (e.1, h + (e.2.map q).sum) := by
  induction t generalizing h with
  | leaf i => simp [run,chain,depths] <;> grind
  | wrap k t ih =>
    simp only [run,depths,chain,List.map_map,ih]
    apply congrArg (fun f => (chain t).map f)
    funext a
    simp only [Function.comp_def,List.map_cons,List.sum_cons]
    exact congrArg (Prod.mk a.1) (by grind)
  | join l r a b => simp only [run,depths,chain,List.map_append,a,b]

#print axioms cost
#print axioms roots
#print axioms pre
end WordTree
