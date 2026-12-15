import WordAuditLive
import WordAuditArrow
namespace WordAudit.Foreign.Weave.WidthScan
open WordRAM WordRAM.Native WordRAM.Ordinary
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 600000
set_option maxRecDepth 3800
variable {s t y r:Slots} {N D n i z m v h:Nat} {xs:List Nat}

def countTo (xs:List Nat) (i:Nat):= (xs.filter (fun j=>j<i)).length

theorem step (d:xs.Nodup) :
    countTo xs (i+1)=countTo xs i+(if i∈xs then 1 else 0):=by
  induction xs with
  | nil=>simp [countTo]
  | cons a xs ih =>
    obtain ⟨no,nd⟩:=List.nodup_cons.mp d
    specialize ih nd
    unfold countTo at ih ⊢
    rcases Nat.lt_trichotomy a i with lt|eq|gt
    · simp [lt,Nat.lt_succ_of_lt lt,show i≠a by omega,ih,Nat.add_comm,Nat.add_left_comm]
    · subst a;simp [no,ih]
    simp [show ¬a<i by omega,show ¬a<i+1 by omega,show i≠a by omega,ih]

def Live (s:Slots) (D N:Nat) (xs:List Nat):=
  ∀z<N,s (D+11*N+3*z+2)<N ↔ z∈xs

def act:= read 18 10 ⋈ₛ (Plot.test 19 18 (copy 24 24) (inc 24)) ⋈ₛ
  inc 10 ⋈ₛ inc 10 ⋈ₛ inc 10 ⋈ₛ inc 11

def scan:=Plot.loop 11 19 act
def keeps (i:Nat):=i≠10 ∧ i≠11 ∧ i≠18 ∧ i≠24

theorem once (s:Slots) :
    ∃t,Paint act s t 8 ∧ t 24=s 24+(if s (s 10)<s 19 then 1 else 0) ∧
      t 10=s 10+3 ∧ t 11=s 11+1 ∧ ∀i,keeps i→t i=s i:=by
  let x:=write s 18 (s (s 10))
  have a:Paint (read 18 10) s x 1:=.act _ _
  have branch:∃y,Paint (.test 19 18 (copy 24 24) (inc 24)) x y 3 ∧
      y 24=s 24+(if s (s 10)<s 19 then 1 else 0) ∧ ∀i,i≠24→y i=x i:=by
    by_cases lt:s (s 10)<s 19
    · let y:=write x 24 (x 24+1)
      refine ⟨y,Paint.branch_no (s:=x) (i:=19) (j:=18) lt (.act x (.inc 24)),?_,fun i n=>by simp [y,write,n]⟩
      rw [ite_eq_left lt]
      rfl
    let y:=write x 24 (x 24)
    refine ⟨y,(Paint.branch_yes (s:=x) (i:=19) (j:=18) (Nat.le_of_not_lt lt) (.act x (.mov (.reg 24) (.reg 24)))).le (by decide),?_,
      fun i n=>by simp [y,write,n]⟩
    rw [ite_eq_right lt]
    rfl
  obtain ⟨y,pay,val,keep⟩:=branch
  let z:=write y 10 (y 10+1)
  let u:=write z 10 (z 10+1)
  let v:=write u 10 (u 10+1)
  let w:=write v 11 (v 11+1)
  have b:Paint (inc 10) y z 1:=.act _ _
  have c:Paint (inc 10) z u 1:=.act _ _
  have d:Paint (inc 10) u v 1:=.act _ _
  have e:Paint (inc 11) v w 1:=.act _ _
  refine ⟨w,a.join (pay.join (b.join (c.join (d.join e)))),val,?_,?_,?_⟩
  · change y 10+3=_
    rw [keep _ (by decide)]
    rfl
  · change y 11+1=_
    rw [keep _ (by decide)]
    rfl
  rintro i ⟨a,b,c,d⟩
  simp [w,v,u,z,x,write,a,b,c,d,keep]

theorem loop (small:26<D+11*N) (nd:xs.Nodup) (live:Live s D N xs)
    (slot:s 10=D+11*N+3*i+2) (pos:s 11=i) (cap:s 19=N)
    (value:s 24=countTo xs i) (tail:i+m=N) :
    ∃y,Paint scan s y (10*m+1) ∧ y 24=countTo xs N ∧ ∀i,keeps i→y i=s i:=by
  induction m generalizing i s with
  | zero=>
    rw [Nat.add_zero] at tail
    exact ⟨s,⟨1,.done (by omega),by omega⟩,tail ▸ value,fun _ _=>rfl⟩
  | succ m ih=>
    obtain ⟨t,a,val,c,d,keep⟩:=once s
    have lt:i<N:=by omega
    have next:Live t D N xs:=by
      intro j n
      rw [keep _ (by unfold keeps;omega)]
      exact live j n
    have incVal:t 24=countTo xs (i+1):=by
      rw [val,value,slot,cap,step nd]
      simp only [live i lt]
    obtain ⟨y,b,found,left⟩:=ih next (i:=i+1) (by omega) (by omega)
      ((keep _ (by unfold keeps;decide)).trans cap) incVal (by omega)
    exact ⟨y,(Paint.more (by omega) a b).le (by omega),found,fun j k=>(left j k).trans (keep j k)⟩

#print axioms loop
end WordAudit.Foreign.Weave.WidthScan
