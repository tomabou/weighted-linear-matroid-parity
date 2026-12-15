import PortPivotBook
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
End-to-end *single pivot* with no schedule, trace, or preloaded vector
assumption. The only runtime inputs are the two legal slot numbers
and the live matrix. A zero entry is rejected without mutation. On
success the shared dispatcher physically appends the sampled vectors,
including an automatic full materialization exactly when width fills.
-/
namespace PortPivotLocal
open Lean.Grind PortBill StencilPivotBuild PortPivotBook
open RollCode (Tape pack)
open RollKernel (Recipe)
open StencilRelink (Buffer Frame)
open TensorBlocks (Table)
open FiveStore (Store eval)
open FiveStoreBudget (rotate)
open PortStencilNext (addr)
open PortPivotProducer (front body)
open FiveBound (width)
open ParityCode ParityRectRun

variable {F P : Type} [Field F] [DecidableEq F] {s : Store F} {x : Tape F}
  {k D n : Nat} (a : Recipe .rect (2*k) (4*k+1))

def times (n : Nat) (s : Store F) (d r : Nat) :=
  if eval s d r=0 then 0 else (rotate (width n) (FivePivot.install s d r)).2

def execution (a : Recipe .rect (2*k) (4*k+1)) (n : Nat) (s : Store F) (d r : Nat) :=
  if eval s d r=0 then firstFee a.tab (width n)+1
  else factor a.tab*(physical n*width n)+
    (1+(StencilEdit.fee a (physical n) (width n) (times n s d r)+18))

def exit (s : Store F) (d r reject ret : Nat) : Nat :=
  if eval s d r=0 then reject else ret

def post (t : Table) (n D reject ret : Nat) (s : Store F) (ctrl : Ctrl F P)
    (x : Tape F) (z : Ctrl F P) :=
  ∃ y, z=pack ctrl y (exit s (x.ix 22) (x.ix 23) reject ret) ∧
    Buffer t (result n s (x.ix 22) (x.ix 23)) (physical n) (width n) D y ∧
    Frame t (physical n) D x y ∧ (eval s (x.ix 22) (x.ix 23)=0 → y.mem 1=0)

variable [IntModule P] [LE P] [DecidableLE P]
  (reject ret : Nat) (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (pre back : Program)

theorem run (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (hd : x.ix 22<physical u.n) (hr : x.ix 23<physical u.n) :
    ∃ z j, Segment (PortController.step (body a reject ret pre back) sc u)
      (pack ctrl x (addr pre)) z j ∧
      j≤execution a u.n s (x.ix 22) (x.ix 23) ∧ post a.tab u.n D reject ret s ctrl x z := by
  by_cases e : eval s (x.ix 22) (x.ix 23)=0
  · obtain ⟨y,j,g,l,val,q,f⟩ := PortPivotProducer.rejectZero reject sc u ctrl pre a ret back b hd hr e
    simp only [execution,post,exit,if_pos e,still _ e]
    exact ⟨_,j,g,l,y,rfl,q,f,fun _ => val⟩
  obtain ⟨y,j,g,l,q⟩ := PortPivotProducer.run reject sc u ctrl pre a ret back b hd hr e
  obtain ⟨z,v,c,h,m,f,k⟩ := PortDispatch.rank a u.n q.buffer q.args q.tag
  have step : FiveStoreBudget.tick (width u.n) s (FivePivot.op (eval s) (x.ix 22) (x.ix 23))=
      some (result u.n s (x.ix 22) (x.ix 23),times u.n s (x.ix 22) (x.ix 23)) := by
    rw [result,times,if_neg e,if_neg e];rfl
  unfold FivePivot.op at step
  rw [h] at step
  obtain ⟨ev,ec⟩ := Prod.mk.inj (Option.some.inj step)
  subst v c
  let p := front a.tab reject pre
  obtain ⟨i,call,price⟩ := PortStencilPortal.call ret sc u ctrl
    (PortController.program [] ++ p) back m
  have tail : Segment (PortController.step (body a reject ret pre back) sc u)
      (pack ctrl y (addr p)) (pack ctrl z ret) i := by
    simpa only [body,PortController.step,PortDispatchLedger.body,PortStencilPortal.wrap_eq,
      List.length_append,addr,p] using call
  simp only [execution,post,exit,if_neg e]
  exact ⟨_,_,PortController.join g tail,by omega,z,rfl,f,q.frame.trans k,fun h => False.elim (e h)⟩

theorem pivot (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (hd : x.ix 22<physical u.n) (hr : x.ix 23<physical u.n)
    (nz : eval s (x.ix 22) (x.ix 23)≠0) :
    ∃ y v j, Segment (PortController.step (body a reject ret pre back) sc u)
      (pack ctrl x (addr pre)) (pack ctrl y ret) j ∧
      j≤execution a u.n s (x.ix 22) (x.ix 23) ∧
      Buffer a.tab v (physical u.n) (width u.n) D y ∧ Frame a.tab (physical u.n) D x y ∧
      eval v=FiveGraft.pivot (eval s) (x.ix 22) (x.ix 23) := by
  obtain ⟨z,j,e,l,y,rfl,q,f,_⟩ := run a reject ret sc u ctrl pre back b hd hr
  rw [exit,if_neg nz] at e
  exact ⟨y,_,j,e,l,q,f,PortPivotBook.pivot _ nz⟩

#print axioms run
#print axioms pivot
end PortPivotLocal
