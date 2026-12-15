import WordFieldOutput

/-! The actual output program follows the current inverse directory to the
row side, and reads a possibly permuted list of walk labels linearly.
Each ordinary pair is inspected once in descending order. A matched
walk label complements the side. This uses no stored terminal answers. -/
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

open ParityMachine (put)
variable {R J ptr : Nat} {pr : Program} {xs : List Nat}

def body (p : Nat) : Program :=
  [.le (.reg 4) (.reg 2) (p+22), -- all pairs read
   .dec (.reg 4) (.reg 4),.dec (.reg 3) (.reg 3),.dec (.reg 3) (.reg 3),
   .dec (.reg 5) (.reg 5),.dec (.reg 5) (.reg 5),
   .mov (.reg 8) (.reg 6),
   .mov (.reg 9) (.ptr 5),.inc (.reg 9) (.reg 9),
   .le (.reg 7) (.reg 8) (p+17), -- end of walk
   .le (.reg 3) (.ptr 8) (p+13),
   .inc (.reg 8) (.reg 8),.jump (p+9),
   .le (.ptr 8) (.reg 3) (p+15),.jump (p+11),
   .le (.ptr 9) (.reg 2) p,.jump (p+19), -- match
   .le (.ptr 9) (.reg 2) (p+19),.jump p, -- no match
   .le (.reg 11) (.reg 4) (p+23),.emit (.reg 4),.jump p,
   .yes,.no]

def Site (pr : Program) (p : Nat) :=
  ∀ i<24,pr.getD (p+i) .abort=(body p).getD i .abort

def cells (ix : Nat→Nat) (ptr : Nat) : List Nat→Prop
  | [] => True
  | i::is => ix ptr=i ∧ cells ix (ptr+1) is

theorem cells.move {f g : Nat→Nat} (h : cells f ptr xs) (lo : 12≤ptr)
    (same : ∀ j,12≤j → g j=f j) : cells g ptr xs := by
  induction xs generalizing ptr with
  | nil => trivial
  | cons i xs ih =>
    rw [cells,same _ lo]
    exact ⟨h.1,ih h.2 (by omega)⟩

def preserve (x y : Ctrl F P) (r : Nat) := (∀ j,j≠r → y.index j=x.index j) ∧ y.result=x.result

def exit (p i : Nat) (xs : List Nat) := if i∈xs then p+15 else p+17

variable (layout : Site pr pc)
include layout

theorem hit (loc : x.pc=pc+9) (cur : x.index 8=ptr) (tag : x.index 3=J)
    (last : x.index 7=ptr+xs.length) (lo : 12≤ptr) (data : cells x.index ptr xs) :
    ∃ y t, Segment (ParityCode.code pr sc u) x y t ∧ y.pc=exit pc J xs ∧
      preserve x y 8 ∧ t≤6*xs.length+1 := by
  induction xs generalizing x ptr with
  | nil =>
    have r : ParityCode.code pr sc u x=.step (jump x (pc+17)) := by
      rw [ParityCode.code,loc,layout 9 (by decide)]
      change ParityCode.decode sc u x (.le (.reg 7) (.reg 8) (pc+17))=_
      simp [ParityCode.decode,Adr.atReg,cur,last,jump]
    exact ⟨_,1,.go r (.stay _),by simp [exit,jump],⟨fun _ _=>rfl,rfl⟩,by simp⟩
  | cons i xs ih =>
    have head := data.1
    rw [List.length_cons] at last
    let a:=jump x (pc+10)
    let b:=jump x (pc+13)
    let c:=jump x (pc+11)
    let d:=ParityRectRun.idx x (pc+12) 8 (ptr+1)
    let e:=jump d (pc+9)
    have r : ParityCode.code pr sc u x=.step a := by
      rw [ParityCode.code,loc,layout 9 (by decide)]
      change ParityCode.decode sc u x (.le (.reg 7) (.reg 8) (pc+17))=_
      simp [ParityCode.decode,Adr.atReg,cur,last,a,jump,loc]
    have ab (yes : J≤i) : ParityCode.code pr sc u a=.step b := by
      rw [ParityCode.code,show a.pc=pc+10 from rfl,layout 10 (by decide)]
      change ParityCode.decode sc u a (.le (.reg 3) (.ptr 8) (pc+13))=_
      simp [ParityCode.decode,Adr.atReg,a,b,jump,tag,cur,head,yes]
    by_cases good : J=i
    · cases good
      have final : ParityCode.code pr sc u b=.step (jump x (pc+15)) := by
        rw [ParityCode.code,show b.pc=pc+13 from rfl,layout 13 (by decide)]
        change ParityCode.decode sc u b (.le (.ptr 8) (.reg 3) (pc+15))=_
        simp [ParityCode.decode,Adr.atReg,b,jump,tag,cur,head]
      exact ⟨_,3,.go r (.go (ab (Nat.le_refl _)) (.go final (.stay _))),by simp [exit,jump],
        ⟨fun _ _=>rfl,rfl⟩,by rw [List.length_cons];omega⟩
    have mid : ∃ t,Segment (ParityCode.code pr sc u) a c t ∧ t≤3 := by
      by_cases le : J≤i
      · let f:=jump x (pc+14)
        have bf : ParityCode.code pr sc u b=.step f := by
          rw [ParityCode.code,show b.pc=pc+13 from rfl,layout 13 (by decide)]
          change ParityCode.decode sc u b (.le (.ptr 8) (.reg 3) (pc+15))=_
          simp [ParityCode.decode,Adr.atReg,b,f,jump,tag,cur,head,show ¬i≤J by omega]
        have fc : ParityCode.code pr sc u f=.step c := by
          rw [ParityCode.code,show f.pc=pc+14 from rfl,layout 14 (by decide)]
          rfl
        exact ⟨3,.go (ab le) (.go bf (.go fc (.stay _))),Nat.le_refl _⟩
      have ac : ParityCode.code pr sc u a=.step c := by
        rw [ParityCode.code,show a.pc=pc+10 from rfl,layout 10 (by decide)]
        change ParityCode.decode sc u a (.le (.reg 3) (.ptr 8) (pc+13))=_
        simp [ParityCode.decode,Adr.atReg,a,c,jump,tag,cur,head,le]
      exact ⟨1,.go ac (.stay _),by decide⟩
    have cd : ParityCode.code pr sc u c=.step d := by
      rw [ParityCode.code,show c.pc=pc+11 from rfl,layout 11 (by decide)]
      change ParityCode.decode sc u c (.inc (.reg 8) (.reg 8))=_
      simp [ParityCode.decode,Adr.atReg,c,d,jump,ParityRectRun.idx,cur]
    have de : ParityCode.code pr sc u d=.step e := by
      rw [ParityCode.code,show d.pc=pc+12 from rfl,layout 12 (by decide)]
      rfl
    have eq (j : Nat) (ne : j≠8) : e.index j=x.index j := by simp [e,d,jump,ParityRectRun.idx,ParityMachine.put,ne]
    obtain ⟨y,t,run,last',keep,fee⟩:=ih (x:=e) (ptr:=ptr+1) rfl rfl tag
      (by rw [eq _ (by decide),last];omega) (by omega)
      (cells.move data.2 (by omega) (fun _ m=>eq _ (by omega)))
    obtain ⟨k,s,low⟩:=mid
    refine ⟨_,_,.go r (PortController.join s (.go cd (.go de run))),?_,?_,?_⟩
    · simpa [exit,good] using last'
    · exact ⟨fun j ne=>(keep.1 j ne).trans (eq j ne),keep.2⟩
    rw [List.length_cons];omega

#print axioms hit
end WordRAM.FieldCPU.Terminal
