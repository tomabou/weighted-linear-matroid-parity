import WordFieldProbe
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

variable (layout : Site pr pc)
include layout

theorem output (pos : x.pc=pc) (h : Ready u g xs R k x) (le : k≤u.g) :
    ∃ t, Walk (ParityCode.code pr sc u) x t (some (kept g k ++ x.result)) ∧
      t≤k*(6*xs.length+15)+2 := by
  induction k generalizing x with
  | zero =>
    have read : ParityCode.code pr sc u x=.step (jump x (pc+22)) := by
      rw [ParityCode.code,pos,show pr.getD pc .abort=(body pc).getD 0 .abort from layout 0 (by decide)]
      change ParityCode.decode sc u x (.le (.reg 4) (.reg 2) (pc+22))=_
      simp [ParityCode.decode,Adr.atReg,h.count,h.zero,jump]
    have done : ParityCode.code pr sc u (jump x (pc+22))=.finish (some x.result) := by
      rw [ParityCode.code,show (jump x (pc+22)).pc=pc+22 from rfl,layout 22 (by decide)]
      rfl
    exact ⟨2,.step read (.finish done),by simp⟩
  | succ k ih =>
    obtain ⟨y,t,s,p,same,hy,fee⟩:=probe (sc:=sc) layout pos h
    by_cases test : g k=0
    · rw [gate,ite_eq_left test] at p
      obtain ⟨j,r,f⟩:=ih p hy (by omega)
      rw [PortController.keptZero _ _ test,←same]
      exact ⟨_,chain s r,by rw [Nat.succ_mul];omega⟩
    rw [gate,ite_eq_right test] at p
    let a:=jump y (pc+20)
    let b:=ParitySquare.state y (pc+21) (pair k::y.result)
    let c:=jump b pc
    have read : ParityCode.code pr sc u y=.step a := by
      rw [ParityCode.code,p,layout 19 (by decide)]
      change ParityCode.decode sc u y (.le (.reg 11) (.reg 4) (pc+23))=_
      simp [ParityCode.decode,Adr.atReg,hy.count,hy.size,p,a,jump,show ¬u.g≤k by omega]
    have emit : ParityCode.code pr sc u a=.step b := by
      rw [ParityCode.code,show a.pc=pc+20 from rfl,layout 20 (by decide)]
      change ParityCode.decode sc u a (.emit (.reg 4))=_
      simp [ParityCode.decode,Adr.atReg,hy.count,a,b,jump,ParitySquare.state,show k<u.g by omega]
    have back : ParityCode.code pr sc u b=.step c := by
      rw [ParityCode.code,show b.pc=pc+21 from rfl,layout 21 (by decide)];rfl
    obtain ⟨j,r,f⟩:=ih (x:=c) rfl (hy.frame (fun _ _ _=>rfl)) (by omega)
    rw [PortController.keptNonzero _ _ test,List.append_assoc,←same]
    exact ⟨_,chain s (.step read (.step emit (.step back r))),by rw [Nat.succ_mul];omega⟩

theorem submit (pos : x.pc=pc) (h : Ready u g xs R (u.g+k) x) (empty : x.result=[]) :
    ∃ t, Walk (ParityCode.code pr sc u) x t (answer u g k) ∧
      t≤(u.g+k)*(6*xs.length+15)+2 := by
  induction k generalizing x with
  | zero =>
    obtain ⟨t,r,f⟩:=output (sc:=sc) layout pos h (Nat.le_refl _)
    rw [empty,List.append_nil] at r
    exact ⟨_,r,f⟩
  | succ k ih =>
    obtain ⟨y,t,s,p,same,hy,fee⟩:=probe (sc:=sc) (k:=u.g+k) layout pos h
    by_cases test : g (u.g+k)=0
    · rw [gate,ite_eq_left test] at p
      obtain ⟨j,r,f⟩:=ih p hy (same.trans empty)
      unfold answer
      rw [checked,ite_eq_left test]
      exact ⟨_,chain s r,by rw [←Nat.add_assoc,Nat.succ_mul];omega⟩
    rw [gate,ite_eq_right test] at p
    have check : ParityCode.code pr sc u y=.step (jump y (pc+23)) := by
      rw [ParityCode.code,p,layout 19 (by decide)]
      change ParityCode.decode sc u y (.le (.reg 11) (.reg 4) (pc+23))=_
      simp [ParityCode.decode,Adr.atReg,hy.count,hy.size,jump]
    have no : ParityCode.code pr sc u (jump y (pc+23))=.finish none := by
      rw [ParityCode.code,show (jump y (pc+23)).pc=pc+23 from rfl,layout 23 (by decide)];rfl
    simp only [answer,checked,ite_eq_right test,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,chain s (.step check (.finish no)),by rw [←Nat.add_assoc,Nat.succ_mul];omega⟩

omit layout in
theorem coded (front back : List Code) :
    Site (erase (front ++ (body front.length).map Code.ordinary ++ back)) front.length := by
  have cl : clean (body front.length) := by
    have e : (body front.length).all (fun a=> !(price a)) = true := by rfl
    exact fun i m=>by simpa using (List.all_eq_true.mp e i m)
  have h:=shrink cl
  have split (a b : List Code) : erase (a++b)=erase a++erase b:=List.map_append
  rw [split,split,h,List.append_assoc]
  intro i lt
  have len : (erase front).length=front.length:=List.length_map _
  have lo : (erase front).length≤front.length+i := by omega
  have hi : i<(body front.length).length := lt
  simp only [List.getD,List.getElem?_append_right lo,len,Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

def cost (u : Input F P) (l : Nat) := (u.g+u.m/2)*(6*l+15)+2

theorem native (C : Codec F f) (H : File b) (weights : Ix b→ Word b) (sc : Scalars P)
    (pos : x.pc=pc) (h : Ready u g xs R (u.g+u.m/2) x) (empty : x.result=[])
    (place : erase q=pr) (pre : Start q u x n) (space : Small b (n+cost u xs.length)) :
    ∃ out t, Native.Run C ⟨image b C u,weights⟩ q (state C H x) (.finish out) t ∧
      reveal out=answer u g (u.m/2) ∧ t≤cost u xs.length := by
  subst pr
  obtain ⟨t,r,fee⟩:=submit (sc:=sc) layout pos h empty
  exact ⟨_,_,complete r pre (space.down (Nat.add_le_add_left fee n)),
     reveals (space.down (by have:=pre.columns;omega)),fee⟩

#print axioms submit
#print axioms native
end WordRAM.FieldCPU.Terminal
