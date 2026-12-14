import PortDoorPrime
import PortDoorResult
import PortClassRun
namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

def assign := (offset 26 37 1 4 ;;ₚ offset 27 36 1 8) ;;ₚ offset 25 41 1 1
def setup := prime ;;ₚ assign
theorem assignRun (sc:Scalars P) (u:Input F P) (size:x.index 1=N) (a:x.index 37=A)
    (v:x.index 36=V) (b:x.index 41=B):
    ∃y,Runs sc u assign x y (22*N+9) ∧ Untouched x y 10 27 ∧
      y.index 24=x.index 24 ∧ y.index 25=B+N ∧ y.index 26=A+4*N ∧ y.index 27=V+8*N:=by
  obtain ⟨z,r,f,h⟩:=offsetRun sc u x 26 37 1 4 (by decide) (by decide) (by decide)
  rw [size] at r
  rw [a,size,Nat.mul_comm N] at h
  obtain ⟨w,g,l,e⟩:=offsetRun sc u z 27 36 1 8 (by decide) (by decide) (by decide)
  rw [f.same 1 (by decide) (by decide),size] at g
  rw [f.same 36 (by decide) (by decide),v,f.same 1 (by decide) (by decide),size,Nat.mul_comm N] at e
  obtain ⟨y,t,m,q⟩:=offsetRun sc u w 25 41 1 1 (by decide) (by decide) (by decide)
  have same (i) (hi:i<11∨27<i∨i=24) : y.index i=x.index i:=
    (m.same _ (by omega) (by omega)).trans ((l.same _ (by omega) (by omega)).trans
      (f.same _ (by omega) (by omega)))
  have low (i) (lo:i<11∨27<i) : w.index i=x.index i:=
    (l.same _ (by omega) (by omega)).trans (f.same _ (by omega) (by omega))
  rw [low _ (by decide),size] at t
  rw [low _ (by decide),low _ (by decide),b,size,Nat.mul_one] at q
  exact ⟨_,((r.seq g).seq t).mono (by omega),⟨fun i h=>same i (by omega),
    m.field.trans (l.field.trans f.field),m.val.trans (l.val.trans f.val),
    m.res.trans (l.res.trans f.res)⟩,same _ (by decide),q,(m.same _ (by decide) (by decide)).trans
    ((l.same _ (by decide) (by decide)).trans h),(m.same _ (by decide) (by decide)).trans e⟩
end PortDoorExec

namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

def cloneOps : List Atom := [.get 16 12,.get 17 13,.save 14 16]
def markOne := fork (.le 17 10) (block [.lit 18 0]) (block [.lit 18 1])
def tellOps : List Atom := [.save 15 18,.inc 11,.inc 12,.inc 13,.inc 14,.inc 15]
def duet := (block cloneOps ;;ₚ markOne) ;;ₚ block tellOps
def duetLoop := loop (.le 1 11) duet

def zone (_N T B i j:Nat):= (j<T∨T+i≤j) ∧ (j<B∨B+i≤j) ∧ (j<10∨18<j)

structure Voice (x:Ctrl F P) (N E A T B i:Nat) : Prop where
  dim:x.index 1=N
  zero:x.index 10=0
  step:x.index 11=i
  side:x.index 12=E+i
  pair:x.index 13=A+i
  here:x.index 14=T+i
  there:x.index 15=B+i

def enc (a:Nat) := if a=0 then 0 else 1

theorem cloneRun (sc:Scalars P) (u:Input F P)
    (p:Voice x N E A T B i)
    (_lo:49≤E) (hi:49≤A) (safe:49≤T) :
    ∃y,Runs sc u (block cloneOps) x y 3 ∧ Keep x y 16 17 (T+i) (T+i+1) ∧
      y.index (T+i)=x.index (E+i) ∧ y.index 17=x.index (A+i) :=by
  let v:=setI x 16 (x.index (E+i))
  let z:=setI v 17 (x.index (A+i))
  let q:=setI z (T+i) (x.index (E+i))
  have h₁:v.index 13=A+i:=(set_ne _ _ (by decide)).trans p.pair
  have h₂:z.index 14=T+i:=(set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans p.here)
  have h₃:z.index 16=x.index (E+i):=(set_ne _ _ (by decide)).trans (set_eq _ _ _)
  have d:Runs sc u (block cloneOps) x q 3:=by
    have h:=straight sc u x cloneOps
    simp only [cloneOps,after,act,p.side] at h
    change Runs _ _ _ _ (setI (setI v 17 (v.index (v.index 13))) _ _) _ at h
    rw [h₁,show v.index (A+i)=x.index (A+i) from set_ne _ _ (by omega),h₂,h₃] at h
    exact h
  exact ⟨_,d,⟨fun j a b=>(set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
    (set_ne _ _ (by omega))),rfl,rfl,rfl⟩,set_eq _ _ _,(set_ne _ _ (by omega)).trans (set_eq _ _ _)⟩

theorem markOneRun (sc:Scalars P) (u:Input F P) (h:x.index 10=0) :
    ∃y,Runs sc u markOne x y 3 ∧ Untouched x y 18 18 ∧ y.index 18=enc (x.index 17) :=by
  by_cases b:x.index 17=0
  · refine ⟨_,(Runs.yes (d:=.le 17 10) (by rw [test,h,b];omega) (straight sc u x [.lit 18 0])
      (block [.lit 18 1])).mono (by decide),⟨fun _ m=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,?_⟩
    rw [enc,ite_eq_left b];rfl
  exact ⟨_,Runs.no (d:=.le 17 10) (by rw [test,h];omega) (straight sc u x [.lit 18 1])
    (block [.lit 18 0]),⟨fun _ m=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,by rw [enc,ite_eq_right b];rfl⟩
end PortDoorExec

namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem tellRun (sc:Scalars P) (u:Input F P)
    (a:Voice x N E A T B i) (h:49≤B):
    ∃y,Runs sc u (block tellOps) x y 6 ∧ Voice y N E A T B (i+1) ∧
      Keep x y 11 15 (B+i) (B+i+1) ∧ y.index (B+i)=x.index 18:=by
  have here:=a.there
  refine ⟨_,straight sc u x tellOps,?_,⟨?_,rfl,rfl,rfl⟩,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp only [tellOps,after,act,a.there]
    all_goals repeat first|rw[set_ne _ _ (by omega)]|rw[set_eq]
    all_goals first |exact a.dim|exact a.zero|rw [a.step]|rw [a.side];omega|rw [a.pair];omega|rw [a.here];omega|omega
  · intro k m g
    simp only [tellOps,after,act,a.there]
    repeat rw [set_ne _ _ (by omega)]
  simp only [tellOps,after,act,a.there]
  repeat rw [set_ne _ _ (by omega)]
  exact set_eq _ _ _

theorem duetRun (sc:Scalars P) (u:Input F P) (a:Voice x N E A T B i)
    (lo:49≤E) (hi:49≤A) (safe:49≤T) (wide:T+N≤B) (small:i<N):
    ∃y,Runs sc u duet x y 12 ∧ Voice y N E A T B (i+1) ∧
      (∀j,j≠T+i→j≠B+i→j<10∨18<j→ y.index j=x.index j) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
      y.index (T+i)=x.index (E+i) ∧ y.index (B+i)=enc (x.index (A+i)):=by
  obtain ⟨v,q,f,w,b⟩:=cloneRun sc u a lo hi safe
  obtain ⟨z,r,h,u₁⟩:=markOneRun sc u ((f.same _ (by decide) (by omega)).trans a.zero)
  rw [b] at u₁
  have eq (j) (hj:j<16): z.index j=x.index j:=
    (h.same _ (by omega)).trans (f.same _ (by omega) (by omega))
  have a₁:Voice z N E A T B i:=
    ⟨(eq _ (by decide)).trans a.dim,(eq _ (by decide)).trans a.zero,
     (eq _ (by decide)).trans a.step,(eq _ (by decide)).trans a.side,
     (eq _ (by decide)).trans a.pair,(eq _ (by decide)).trans a.here,
     (eq _ (by decide)).trans a.there⟩
  obtain ⟨y,t,p,l,g⟩:=tellRun sc u a₁ (by omega)
  refine ⟨_,(q.seq r).seq t,p,?_,l.field.trans (h.field.trans f.field),
    l.val.trans (h.val.trans f.val),l.res.trans (h.res.trans f.res),
    (l.same _ (by omega) (by omega)).trans ((h.same _ (by omega)).trans w),g.trans u₁⟩
  intro j ht hb s
  exact (l.same _ (by omega) (by omega)).trans ((h.same _ (by omega)).trans
    (f.same _ (by omega) (by omega)))
end PortDoorExec

namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem duetLoopRun (sc:Scalars P) (u:Input F P) (a:Voice x N E A T B 0)
    (lo:49≤E) (hi:49≤A) (low:E+N≤T) (high:A+N≤T) (wide:T+N≤B):
    ∃y,Runs sc u duetLoop x y (N*14+1) ∧ Keep x y 10 18 T (B+N) ∧
      ∀i,i<N→y.index (T+i)=x.index (E+i) ∧ y.index (B+i)=enc (x.index (A+i)) :=by
  let I (i:Nat) (y:Ctrl F P):=Voice y N E A T B i ∧ Keep x y 10 18 T (B+N) ∧
    ∀j,j<i→y.index (T+j)=x.index (E+j) ∧ y.index (B+j)=enc (x.index (A+j))
  have base:I 0 x:=⟨a,Keep.refl _ _ _ _ _,fun _ h=>False.elim (by omega)⟩
  have step (i) (mi:i<N) (y) (p:I i y) :
      ¬test y (.le 1 11) ∧ ∃z,Runs sc u duet y z 12 ∧ I (i+1) z:=by
    obtain ⟨z,h,e,f,q,v,t,s,b⟩:=duetRun sc u p.1 lo hi (by omega) wide mi
    refine ⟨?_,_,h,e,p.2.1.trans ⟨?_,q,v,t⟩,?_⟩
    · rw [test,p.1.dim,p.1.step];omega
    · intro j u v;exact f _ (by omega) (by omega) u
    intro j m
    by_cases ji:j=i
    · subst j
      rw [s,b,p.2.1.same (E+i) (by omega) (by omega),p.2.1.same (A+i) (by omega) (by omega)]
      exact ⟨rfl,rfl⟩
    rw [f (T+j) (by omega) (by omega) (by omega),f (B+j) (by omega) (by omega) (by omega)]
    exact p.2.2 j (by omega)
  have done y (h:I N y):test y (.le 1 11):=by rw [test,h.1.dim,h.1.step];omega
  obtain ⟨z,q,_,f,g⟩:=iterate I base step done
  exact ⟨_,q,f,g⟩
end PortDoorExec

namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

def reserve := (offset 27 37 1 12 ;;ₚ offset 36 37 1 17) ;;ₚ offset 37 37 1 16
def early : List Atom:=[.mov 35 1,.lit 10 0,.lit 11 0,.mov 12 39,.mov 13 26,.mov 14 37,.mov 15 36]
def route := ((reserve ;;ₚ block early) ;;ₚ duetLoop)
structure Raw (x:Ctrl F P) (A E N:Nat):Prop where
  dim:x.index 1=N
  table:x.index 26=A+4*N
  arena:x.index 37=A
  extent:x.index 39=E

structure Paths (x:Ctrl F P) (A E N:Nat):Prop where
  target:x.index 27=A+12*N
  bits:x.index 36=A+17*N
  labels:x.index 37=A+16*N
  table:x.index 26=A+4*N
  extent:x.index 39=E
  dim:x.index 1=N

theorem reserveRun (sc:Scalars P) (u:Input F P) (a:Raw x A E N):
    ∃y,Runs sc u reserve x y (54*N+9) ∧ Paths y A E N ∧
      (∀i,i≠27→i≠36→i≠37→i≠11→y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result:=by
  obtain ⟨b,r,f,h⟩:=offsetRun sc u x 27 37 1 12 (by decide) (by decide) (by decide)
  rw [a.dim] at r
  rw [a.arena,a.dim,Nat.mul_comm N] at h
  obtain ⟨z,g,l,e⟩:=offsetRun sc u b 36 37 1 17 (by decide) (by decide) (by decide)
  rw [f.same 1 (by decide) (by decide),a.dim] at g
  rw [f.same 37 (by decide) (by decide),a.arena,f.same 1 (by decide) (by decide),a.dim,Nat.mul_comm N] at e
  obtain ⟨y,t,m,q⟩:=offsetRun sc u z 37 37 1 16 (by decide) (by decide) (by decide)
  have same (i) (a:i≠27) (b:i≠36) (c:i≠37) (d:i≠11) : y.index i=x.index i:=
    (m.same _ (by omega) (by omega)).trans ((l.same _ (by omega) (by omega)).trans
      (f.same _ (by omega) (by omega)))
  have low (i) (lo:i=1∨i=37) : z.index i=x.index i:=
    (l.same _ (by omega) (by omega)).trans (f.same _ (by omega) (by omega))
  rw [low _ (by decide),a.dim] at t
  rw [low _ (by decide),low _ (by decide),a.arena,a.dim,Nat.mul_comm N] at q
  exact ⟨_,((r.seq g).seq t).mono (by omega),
    ⟨(m.same _ (by decide) (by decide)).trans ((l.same _ (by decide) (by decide)).trans h),
      (m.same _ (by decide) (by decide)).trans e,q,
      (same _ (by decide) (by decide) (by decide) (by decide)).trans a.table,
      (same _ (by decide) (by decide) (by decide) (by decide)).trans a.extent,
      (same _ (by decide) (by decide) (by decide) (by decide)).trans a.dim⟩,
    same,m.field.trans (l.field.trans f.field),m.val.trans (l.val.trans f.val),
    m.res.trans (l.res.trans f.res)⟩

theorem earlyRun (sc:Scalars P) (u:Input F P) (a:Paths x A E N):
    ∃y,Runs sc u (block early) x y 7 ∧ Voice y N E (A+4*N) (A+16*N) (A+17*N) 0 ∧
      y.index 35=N ∧ (∀i,i≠35→(i<10∨15<i)→y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result :=by
  refine ⟨_,straight sc u x early,⟨a.dim,rfl,rfl,?_,?_,?_,?_⟩,a.dim,?_,rfl,rfl,rfl⟩
  · exact a.extent
  · exact a.table
  · exact a.labels
  · exact a.bits
  intro i j q
  simp only [early,after,act];repeat rw [set_ne _ _ (by omega)]

#print axioms assignRun
#print axioms cloneRun
#print axioms markOneRun
#print axioms tellRun
#print axioms duetRun
#print axioms duetLoopRun
#print axioms reserveRun
#print axioms earlyRun
end PortDoorExec
