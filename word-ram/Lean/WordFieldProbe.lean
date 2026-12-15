import WordFieldHit
namespace WordRAM.FieldCPU.Terminal
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open PortController (answer checked kept selected mark)
open ParitySquare (Walk)
set_option maxHeartbeats 1500000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Answer}

variable {R J ptr : Nat} {pr : Program} {xs : List Nat} {g : Nat→F}
open ParityRectRun (idx)

structure Ready (u : Input F P) (g : Nat→F) (xs : List Nat) (R k : Nat) (x : Ctrl F P) : Prop where
  zero : x.index 2=0
  label : x.index 3=2*k
  count : x.index 4=k
  panel : x.index 5=R+2*k
  beginAt : 12≤x.index 6
  endAt : x.index 7=x.index 6+xs.length
  size : x.index 11=u.g
  list : cells x.index (x.index 6) xs
  lo : 12≤R
  lookup : ∀j<k, 12≤x.index (R+2*j)+1 ∧
    (x.index (x.index (R+2*j)+1)=0 ↔ (g j≠0 ↔ 2*j∉xs))

theorem Ready.frame (h : Ready u g xs R k x) (eq : ∀r, r≠8 → r≠9 → y.index r=x.index r) :
    Ready u g xs R k y := by
  have t (j : Nat) (e : 12≤j) := eq j (by omega) (by omega)
  have lo:=h.lo
  refine ⟨(eq 2 (by decide) (by decide)).trans h.zero,(eq 3 (by decide) (by decide)).trans h.label,
    (eq 4 (by decide) (by decide)).trans h.count,(eq 5 (by decide) (by decide)).trans h.panel,
    ?_,?_,(eq 11 (by decide) (by decide)).trans h.size,?_,lo,?_⟩
  · rw [eq 6 (by decide) (by decide)];exact h.beginAt
  · rw [eq 7 (by decide) (by decide),eq 6 (by decide) (by decide)];exact h.endAt
  · rw [eq 6 (by decide) (by decide)];exact h.list.move h.beginAt t
  intro j lt
  have a:=h.lookup j lt
  rw [t _ (by omega),t _ a.1];exact a

variable (layout : Site pr pc)
include layout
theorem prep (pos : x.pc=pc) (h : Ready u g xs R (k+1) x) :
    ∃ y, Segment (ParityCode.code pr sc u) x y 9 ∧ y.pc=pc+9 ∧ y.result=x.result ∧
      Ready u g xs R k y ∧ y.index 8=y.index 6 ∧
      (y.index (y.index 9)=0 ↔ (g k≠0 ↔ 2*k∉xs)) ∧ 12≤y.index 9 := by
  let a0:=jump x (pc+1)
  have e0 : ParityCode.code pr sc u x=.step a0 := by
    rw [ParityCode.code,pos,show pr.getD pc .abort=(body pc).getD 0 .abort from layout 0 (by decide)]
    change ParityCode.decode sc u x (.le (.reg 4) (.reg 2) (pc+22))=_
    simp [ParityCode.decode,Adr.atReg,h.count,h.zero,pos,a0,jump]
  let a1:=ParityRectRun.idx a0 (pc+2) 4 (a0.index 4-1)
  have e1 : ParityCode.code pr sc u a0=.step a1 := by
    rw [ParityCode.code,show a0.pc=pc+1 from rfl,layout 1 (by decide)]
    rfl
  let a2:=ParityRectRun.idx a1 (pc+3) 3 (a1.index 3-1)
  have e2 : ParityCode.code pr sc u a1=.step a2 := by
    rw [ParityCode.code,show a1.pc=pc+2 from rfl,layout 2 (by decide)]
    rfl
  let a3:=ParityRectRun.idx a2 (pc+4) 3 (a2.index 3-1)
  have e3 : ParityCode.code pr sc u a2=.step a3 := by
    rw [ParityCode.code,show a2.pc=pc+3 from rfl,layout 3 (by decide)]
    rfl
  let a4:=ParityRectRun.idx a3 (pc+5) 5 (a3.index 5-1)
  have e4 : ParityCode.code pr sc u a3=.step a4 := by
    rw [ParityCode.code,show a3.pc=pc+4 from rfl,layout 4 (by decide)]
    rfl
  let a5:=ParityRectRun.idx a4 (pc+6) 5 (a4.index 5-1)
  have e5 : ParityCode.code pr sc u a4=.step a5 := by
    rw [ParityCode.code,show a4.pc=pc+5 from rfl,layout 5 (by decide)]
    rfl
  let a6:=ParityRectRun.idx a5 (pc+7) 8 (a5.index 6)
  have e6 : ParityCode.code pr sc u a5=.step a6 := by
    rw [ParityCode.code,show a5.pc=pc+6 from rfl,layout 6 (by decide)]
    rfl
  let a7:=ParityRectRun.idx a6 (pc+8) 9 (a6.index (a6.index 5))
  have e7 : ParityCode.code pr sc u a6=.step a7 := by
    rw [ParityCode.code,show a6.pc=pc+7 from rfl,layout 7 (by decide)]
    rfl
  let a8:=ParityRectRun.idx a7 (pc+9) 9 (a7.index 9+1)
  have e8 : ParityCode.code pr sc u a7=.step a8 := by
    rw [ParityCode.code,show a7.pc=pc+8 from rfl,layout 8 (by decide)]
    rfl
  have seq : Segment (ParityCode.code pr sc u) x a8 9 :=
    .go e0 (.go e1 (.go e2 (.go e3 (.go e4 (.go e5 (.go e6 (.go e7 (.go e8 (.stay _)))))))))
  have bound (r : Nat) (e : 12≤r) : a8.index r=x.index r := by
    simp only [a8,a7,a6,a5,a4,a3,a2,a1,a0,jump,ParityRectRun.idx,ParityMachine.put];grind
  have a : a6.index 5=R+2*k := by
    change x.index 5-1-1=R+2*k
    rw [h.panel];omega
  have w : a8.index 9=x.index (R+2*k)+1 := by
    change a6.index (a6.index 5)+1=_
    rw [a]
    have lo:=h.lo
    simp only [a6,a5,a4,a3,a2,a1,a0,jump,ParityRectRun.idx,ParityMachine.put];grind
  have p:=h.lookup k (by omega)
  refine ⟨_,seq,rfl,rfl,⟨h.zero,?_,?_,a,h.beginAt,h.endAt,h.size,?_,h.lo,?_⟩,rfl,?_,?_⟩
  · change x.index 3-1-1=2*k;rw [h.label];omega
  · change x.index 4-1=k;rw [h.count];rfl
  · exact h.list.move h.beginAt bound
  · intro j lt
    have yes:=h.lookup j (by omega)
    have lo:=h.lo
    rw [bound _ (by omega),bound _ yes.1];exact yes
  · rw [w,bound _ p.1];exact p.2
  rw [w];exact p.1

def gate (p : Nat) (w : F) := if w=0 then p else p+19

theorem probe (pos : x.pc=pc) (h : Ready u g xs R (k+1) x) :
    ∃ y t, Segment (ParityCode.code pr sc u) x y t ∧ y.pc=gate pc (g k) ∧ y.result=x.result ∧
      Ready u g xs R k y ∧ t≤6*xs.length+12 := by
  obtain ⟨z,beginAt,p,r,l,cur,sense,bd⟩:=prep (sc:=sc) layout pos h
  obtain ⟨y,t,run,atEnd,keep,fee⟩:=hit (sc:=sc) (u:=u) layout p cur l.label l.endAt l.beginAt l.list
  have side : y.index (y.index 9)=0 ↔ (g k≠0 ↔ 2*k∉xs) := by
    rw [keep.1 9 (by decide),keep.1 _ (by omega)];exact sense
  have a:=l.frame (y:=y) (fun j ne _=>keep.1 j ne)
  have start:=PortController.join beginAt run
  have same:=keep.2.trans r
  by_cases yes : 2*k∈xs
  · rw [exit,ite_eq_left yes] at atEnd
    have read : ParityCode.code pr sc u y=.step (jump y (if y.index (y.index 9)=0 then pc else pc+16)) := by
      rw [ParityCode.code,atEnd,layout 15 (by decide)]
      change ParityCode.decode sc u y (.le (.ptr 9) (.reg 2) pc)=_
      simp [ParityCode.decode,Adr.atReg,a.zero,atEnd,jump];split<;>rfl
    by_cases off : g k=0
    · rw [ite_eq_left (side.mpr (by simp [off,yes]))] at read
      exact ⟨_,_,PortController.join start (.go read (.stay _)),by simp [gate,off,jump],
        same,a.frame (fun _ _ _=>rfl),by omega⟩
    rw [ite_eq_right (show y.index (y.index 9)≠0 by simp [side,off,yes])] at read
    have jump' : ParityCode.code pr sc u (jump y (pc+16))=.step (jump y (pc+19)) := by
      rw [ParityCode.code,show (jump y (pc+16)).pc=pc+16 from rfl,layout 16 (by decide)]
      rfl
    exact ⟨_,_,PortController.join start (.go read (.go jump' (.stay _))),by simp [gate,off,jump],
      same,a.frame (fun _ _ _=>rfl),by omega⟩
  rw [exit,ite_eq_right yes] at atEnd
  have read : ParityCode.code pr sc u y=.step (jump y (if y.index (y.index 9)=0 then pc+19 else pc+18)) := by
    rw [ParityCode.code,atEnd,layout 17 (by decide)]
    change ParityCode.decode sc u y (.le (.ptr 9) (.reg 2) (pc+19))=_
    simp [ParityCode.decode,Adr.atReg,a.zero,atEnd,jump];split<;>rfl
  by_cases off : g k=0
  · rw [ite_eq_right (show y.index (y.index 9)≠0 by simp [side,off,yes])] at read
    have jump' : ParityCode.code pr sc u (jump y (pc+18))=.step (jump y pc) := by
      rw [ParityCode.code,show (jump y (pc+18)).pc=pc+18 from rfl,layout 18 (by decide)]
      rfl
    exact ⟨_,_,PortController.join start (.go read (.go jump' (.stay _))),by simp [gate,off,jump],
      same,a.frame (fun _ _ _=>rfl),by omega⟩
  rw [ite_eq_left (side.mpr (by simp [off,yes]))] at read
  exact ⟨_,_,PortController.join start (.go read (.stay _)),by simp [gate,off,jump],
    same,a.frame (fun _ _ _=>rfl),by omega⟩

#print axioms probe
end WordRAM.FieldCPU.Terminal
