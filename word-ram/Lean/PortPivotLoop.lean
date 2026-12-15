import PortPivotSeries
import PortPivotGate
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
One literal program for every stream length and every matrix.
The dispatcher always jumps back to the queue cursor. The zero
exit and normal completion have distinct caller-chosen addresses.
-/
namespace PortPivotLoop
open Lean.Grind PortBill PortPivotSeries StencilPivotQueue StencilPivotCursor
open PortPivotBook (result)
open PortPivotLocal (execution)
open PortPivotGate (charge pre)
open PortPivotGuard (codeAt extend)
open PortStencilNext (addr)
open RollCode (Tape pack)
open RollKernel (Recipe)
open StencilRelink (Buffer Frame)
open FiveStore (Store eval)
open FiveBound (width)
open ParityCode ParityRectRun

variable {F P : Type} [Field F] [DecidableEq F] {x : Tape F} {s : Store F}
  {k D d r : Nat} {xs : Pairs} (a : Recipe .rect (2*k) (4*k+1))

def duration (n : Nat) (s : Store F) : Pairs → Nat
  | [] => 0
  | (d,r)::xs => charge (physical n)+execution a n s d r+duration n (result n s d r) xs

def body (a : Recipe .rect (2*k) (4*k+1)) (reject done : Nat) (p back : Program) :=
  PortPivotProducer.body a reject (addr p) (pre a.tab p done) back

variable [IntModule P] [LE P] [DecidableLE P]
  (reject done : Nat) (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (p back : Program)

theorem installed :
    ∃ tail, PortController.step (body a reject done p back) sc u =
      code (codeAt (pre a.tab p done) tail) sc u := by
  rw [body,PortPivotProducer.body,PortPivotGuard.installed]
  unfold PortPivotProducer.front
  rw [PortPivotGuard.extEq,PortPivotGuard.testEq,PortPivotGuard.extEq]
  exact ⟨_,rfl⟩

theorem stop (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (q : Queue a.tab (physical u.n) D x []) :
    ∃ y j, Segment (PortController.step (body a reject done p back) sc u)
      (pack ctrl x (addr p)) (pack ctrl y done) j ∧ j≤charge (physical u.n) ∧
      Buffer a.tab s (physical u.n) (width u.n) D y ∧
      Queue a.tab (physical u.n) D y [] ∧ Stable a.tab (physical u.n) D x y := by
  obtain ⟨tail,e⟩ := installed a reject done sc u p back
  obtain ⟨y,j,g,l,b',q',f⟩ := PortPivotGate.finish done sc u ctrl p tail b q
  rw [e]
  exact ⟨y,j,g,l,b',q',Stable.frame f⟩

theorem lap (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (q : Queue a.tab (physical u.n) D x ((d,r)::xs))
    (hd : d<physical u.n) (hr : r<physical u.n) :
    ∃ y j, Segment (PortController.step (body a reject done p back) sc u)
      (pack ctrl x (addr p)) (pack ctrl y (PortPivotLocal.exit s d r reject (addr p))) j ∧
      j≤charge (physical u.n)+execution a u.n s d r ∧
      Buffer a.tab (result u.n s d r) (physical u.n) (width u.n) D y ∧
      Queue a.tab (physical u.n) D y xs ∧ Stable a.tab (physical u.n) D x y ∧
      (eval s d r=0 → y.mem 1=0) := by
  obtain ⟨tail,e⟩ := installed a reject done sc u p back
  obtain ⟨z,j,g,l,b',q',left,right,f⟩ := PortPivotGate.fetch done sc u ctrl p tail b q
  rw [←e] at g
  obtain ⟨z',i,h,m,y,eq,buf,frame,zero⟩ :=
    PortPivotLocal.run a reject (addr p) sc u ctrl (pre a.tab p done) back b'
      (by rw [left];exact hd) (by rw [right];exact hr)
  rw [eq,left,right] at h
  rw [left,right] at m buf zero
  exact ⟨y,_,PortController.join g h,by omega,buf,q'.hold frame,f.trans (Stable.frame frame),zero⟩

theorem consume (rest : Pairs) (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (q : Queue a.tab (physical u.n) D x (xs++rest))
    (legal : Legal (physical u.n) (eval s) xs) :
    ∃ y j, Segment (PortController.step (body a reject done p back) sc u)
      (pack ctrl x (addr p)) (pack ctrl y (addr p)) j ∧ j≤duration a u.n s xs ∧
      Buffer a.tab (store u.n s xs) (physical u.n) (width u.n) D y ∧
      Queue a.tab (physical u.n) D y rest ∧ Stable a.tab (physical u.n) D x y := by
  induction xs generalizing s x with
  | nil => exact ⟨x,0,.stay _,Nat.zero_le _,b,q,Stable.refl _ _ _ _⟩
  | cons v xs ih =>
    obtain ⟨d,r⟩ := v
    rw [Legal] at legal
    rw [List.cons_append] at q
    obtain ⟨u',i,g,l,b',q',f,_⟩ := lap a reject done sc u ctrl p back b q legal.1 legal.2.1
    rw [PortPivotLocal.exit,if_neg legal.2.2.1] at g
    have good : Legal (physical u.n) (eval (result u.n s d r)) xs := by
      rw [PortPivotBook.pivot _ legal.2.2.1];exact legal.2.2.2
    obtain ⟨y,j,h,m,buf,queue,stable⟩ := ih b' q' good
    exact ⟨y,_,PortController.join g h,by rw [duration];omega,buf,queue,f.trans stable⟩

theorem run (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (q : Queue a.tab (physical u.n) D x xs)
    (legal : Legal (physical u.n) (eval s) xs) :
    ∃ y j, Segment (PortController.step (body a reject done p back) sc u)
      (pack ctrl x (addr p)) (pack ctrl y done) j ∧
      j≤duration a u.n s xs + charge (physical u.n) ∧
      Buffer a.tab (store u.n s xs) (physical u.n) (width u.n) D y ∧
      Queue a.tab (physical u.n) D y [] ∧ Stable a.tab (physical u.n) D x y ∧
      eval (store u.n s xs)=ambient (eval s) xs := by
  obtain ⟨z,i,e,l,b',q',f⟩ := consume a reject done sc u ctrl p back [] b
    (by rw [List.append_nil];exact q) legal
  obtain ⟨y,j,h,m,buf,queue,stable⟩ := stop a reject done sc u ctrl p back b' q'
  exact ⟨y,_,PortController.join e h,by omega,buf,queue,f.trans stable,agreement _ legal⟩

theorem rejectAt {rest : Pairs} (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (q : Queue a.tab (physical u.n) D x (xs++(d,r)::rest))
    (legal : Legal (physical u.n) (eval s) xs) (hd : d<physical u.n) (hr : r<physical u.n)
    (zero : ambient (eval s) xs d r=0) :
    ∃ y j, Segment (PortController.step (body a reject done p back) sc u)
      (pack ctrl x (addr p)) (pack ctrl y reject) j ∧
      j≤duration a u.n s xs + charge (physical u.n)+
        (StencilPivotBuild.firstFee a.tab (width u.n)+1) ∧
      Buffer a.tab (store u.n s xs) (physical u.n) (width u.n) D y ∧
      Queue a.tab (physical u.n) D y rest ∧ Stable a.tab (physical u.n) D x y ∧ y.mem 1=0 := by
  obtain ⟨z,i,e,l,b',q',f⟩ := consume a reject done sc u ctrl p back _ b q legal
  obtain ⟨y,j,h,m,buf,queue,stable,val⟩ := lap a reject done sc u ctrl p back b' q' hd hr
  have bad : eval (store u.n s xs) d r=0 := by rw [agreement _ legal];exact zero
  rw [PortPivotLocal.exit,if_pos bad] at h
  rw [execution,if_pos bad] at m
  rw [PortPivotBook.still _ bad] at buf
  exact ⟨y,_,PortController.join e h,by omega,buf,queue,f.trans stable,val bad⟩

#print axioms installed
#print axioms lap
#print axioms consume
#print axioms run
#print axioms rejectAt
end PortPivotLoop
