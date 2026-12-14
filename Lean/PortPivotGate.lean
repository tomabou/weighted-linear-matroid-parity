import StencilPivotFetch
import PortPivotGuard
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A real backwards edge is used: after the dispatcher's literal return,
the caller re-enters the cursor lookup, tests for the end of the list,
and only then reads and consumes a pair. Thus an empty list and the last
successful return do not attempt an extra field query.
-/
namespace PortPivotGate
open Lean.Grind StencilCode StencilPivotQueue StencilPivotCursor StencilPivotFetch
  PortPivotGuard ParityCode ParityRectRun
open PortStencilNext (addr)
open RollCode (Tape pack branch)
open StencilRelink (Buffer Frame)
open TensorBlocks (Table)
open FiveStore (Store)

def testAt (p : Program) (done : Nat) := p ++ [branch 11 12 done]
def screen (t : Table) (p : Program) (done : Nat) := testAt (extend p (seek t)) done
def pre (t : Table) (p : Program) (done : Nat) := extend (screen t p done) cmd

def charge (N : Nat) := fee N + 1 + 5

theorem pos (p : Program) (done : Nat) : addr (testAt p done)=addr p+1 := by
  simp [testAt,addr,Nat.add_assoc]

theorem eqn (p tail : Program) (done : Nat) :
    codeAt (testAt p done) tail=codeAt p (branch 11 12 done::tail) := by
  simp only [codeAt,testAt,List.append_assoc,List.cons_append,List.nil_append]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {s : Store F} {x : Tape F} {N w D d r : Nat} {t : Table} {xs : Pairs}
  (done : Nat) (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (p tail : Program)

theorem stop (h : x.ix 12≤x.ix 11) :
    Segment (code (codeAt (testAt p done) tail) sc u)
      (pack ctrl x (addr p)) (pack ctrl x done) 1 := by
  rw [eqn]
  have g := RollCode.halt sc u (PortController.program []++p) tail ctrl x 11 12 done h
  rw [List.length_append] at g
  exact .go g (.stay _)

theorem go (h : x.ix 11<x.ix 12) :
    Segment (code (codeAt (testAt p done) tail) sc u)
      (pack ctrl x (addr p)) (pack ctrl x (addr (testAt p done))) 1 := by
  rw [pos,eqn]
  have g := RollCode.enter sc u (PortController.program []++p) tail ctrl x 11 12 done h
  rw [List.length_append] at g
  exact .go g (.stay _)

theorem finish (b : Buffer t s N w D x) (q : Queue t N D x []) :
    ∃ y j, Segment (code (codeAt (pre t p done) tail) sc u)
      (pack ctrl x (addr p)) (pack ctrl y done) j ∧
      j≤charge N ∧ Buffer t s N w D y ∧ Queue t N D y [] ∧ Frame t N D x y := by
  obtain ⟨y,e,a,f⟩ := prepare b q
  let v := extend p (seek t)
  let rest := emit cmd (addr (screen t p done))++tail
  obtain ⟨j,g,l⟩ := blockRun sc u ctrl p (branch 11 12 done::rest) e
  have test := stop done sc u ctrl v rest (empty a)
  rw [eqn] at test
  rw [pre,extEq,screen,eqn]
  exact ⟨y,_,PortController.join g test,by unfold charge;omega,a.buffer,a.queue,f⟩

theorem fetch (b : Buffer t s N w D x) (q : Queue t N D x ((d,r)::xs)) :
    ∃ y j, Segment (code (codeAt (pre t p done) tail) sc u)
      (pack ctrl x (addr p)) (pack ctrl y (addr (pre t p done))) j ∧
      j≤charge N ∧ Buffer t s N w D y ∧ Queue t N D y xs ∧
      y.ix 22=d ∧ y.ix 23=r ∧ Stable t N D x y := by
  obtain ⟨z,e,a,f⟩ := prepare b q
  let v := extend p (seek t)
  let rest := emit cmd (addr (screen t p done))++tail
  obtain ⟨j,g,l⟩ := blockRun sc u ctrl p (branch 11 12 done::rest) e
  have test := go done sc u ctrl v rest (more a)
  rw [eqn] at test
  have first : Segment (code (codeAt (screen t p done) rest) sc u)
      (pack ctrl x (addr p)) (pack ctrl z (addr (screen t p done))) (1+j) := by
    rw [screen,eqn];exact PortController.join g test
  obtain ⟨y,o,u',q',d',r',s'⟩ := consume a
  obtain ⟨i,h,m⟩ := blockRun sc u ctrl (screen t p done) tail o
  rw [extEq] at h
  rw [pre,extEq]
  exact ⟨y,_,PortController.join first h,by unfold charge;omega,u',q',d',r',
    (Stable.frame f).trans s'⟩

#print axioms stop
#print axioms go
#print axioms finish
#print axioms fetch
end PortPivotGate
