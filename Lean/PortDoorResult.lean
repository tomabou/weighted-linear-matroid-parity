import PortDoorPartner
import PortSwingPass
import PortSwingStripe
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


structure Fade (x y : Ctrl F P) (a b : Nat) : Prop where
  same : ∀j,j<a∨b<j→y.index j=x.index j
  val : ∀j,j<12∨13<j→y.value j=x.value j
  field : y.field=x.field
  res : y.result=x.result

theorem Fade.trans (p:Fade x y i j) (q:Fade y z i j) : Fade x z i j :=
  ⟨fun _ a=>(q.same _ a).trans (p.same _ a),fun _ a=>(q.val _ a).trans (p.val _ a),
  q.field.trans p.field,q.res.trans p.res⟩
theorem Fade.start (x:Ctrl F P) (i j : Nat) : Fade x x i j:=
  ⟨fun _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
theorem Fade.fromSmall (f:Untouched x y i j) : Fade x y i j:=
  ⟨f.same,fun _ _=>congrFun f.val _,f.field,f.res⟩
theorem Fade.span (f:Fade x y i j) (l:k≤i) (h:j≤r): Fade x y k r:=
  ⟨fun _ p=>f.same _ (by omega),f.val,f.field,f.res⟩
theorem Fade.keyEq (f:Fade x y i j) (p:13<k): key y k=key x k:= by
  rw [key,key,f.val k (by omega),f.val (k+1) (by omega)]

def addPair : List Atom :=
  [.addW (.reg 12) (.reg 12) (.ptr 12),.inc 12,
   .addW (.reg 13) (.reg 13) (.ptr 12),.inc 12]
def zeroPair : List Atom :=
  [.subW (.reg 12) (.reg 12) (.reg 12),.subW (.reg 13) (.reg 13) (.reg 13)]
def passPair : List Atom := [.inc 12,.inc 12]

theorem addRun (sc : Scalars P) (u : Input F P)
    (s:x.index 12=p) (l:13<p) :
    ∃y,Runs sc u (block addPair) x y 4 ∧ Fade x y 12 12 ∧
      y.index 12=p+2 ∧ key y 12=key x 12+key x p := by
  refine ⟨_,straight sc u x addPair,⟨?_,?_,rfl,rfl⟩,?_,?_⟩
  · intro i h
    simp [addPair,after,act,setI,put,setV,show i≠12 by omega]
  · intro i h
    simp [addPair,after,act,setI,put,setV,Adr.atReg,show i≠12 by omega,show i≠13 by omega]
  · change x.index 12+1+1=_
    rw [s]
  simp [key,addPair,after,act,setI,put,setV,Adr.atReg,s,show p+1≠12 by omega]
  all_goals rfl

def debit := fork (.le 15 10) (block passPair)
   (fork (.le 16 10) (block passPair) (block addPair))

theorem debitRun (sc : Scalars P) (u : Input F P)
    (s:x.index 12=p) (l:13<p) (zero:x.index 10=0) :
    ∃y,Runs sc u debit x y 8 ∧ Fade x y 12 12 ∧ y.index 12=p+2 ∧
      key y 12=if x.index 15≠0 ∧ x.index 16≠0 then key x 12 + key x p else key x 12 := by
  have no : Runs sc u (block passPair) x (setI (setI x 12 (x.index 12+1)) 12 (x.index 12+2)) 2:=
    straight sc u x passPair
  by_cases h:x.index 15≠0∧x.index 16≠0
  · rw [ite_eq_left h]
    obtain ⟨y,g,m,r,a⟩:=addRun sc u s l
    exact ⟨_,Runs.no (d:=.le 15 10) (by rw [test,zero];omega)
      (Runs.no (d:=.le 16 10) (by rw [test,zero];omega) g _) _,m,r,a⟩
  rw [ite_eq_right h]
  refine ⟨setI (setI x 12 (x.index 12+1)) 12 (x.index 12+2),?_,⟨?_,fun _ _=>rfl,rfl,rfl⟩,?_,rfl⟩
  · by_cases e:x.index 15=0
    · exact (Runs.yes (d:=.le 15 10) (by rw [test,e];omega) no _).mono (by decide)
    exact (Runs.no (d:=.le 15 10) (by rw [test,zero];omega)
      (Runs.yes (d:=.le 16 10) (by rw [test,zero];omega) no _) _).mono (by decide)
  · intro i d;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  rw [set_eq,s]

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


open ParityBud (price)
open ParityOptimal (price_append)
def amount (x : Ctrl F P) (B D M i : Nat) :=
  price (fun j=>key x (D+2*j))
    ((List.range i).filter fun j=>decide (x.index (B+j)≠0) && decide (x.index (M+j)≠0))

theorem nextAmount (x:Ctrl F P) (B D M i : Nat) :
    amount x B D M (i+1)=
    if x.index (B+i)≠0 ∧ x.index (M+i)≠0 then amount x B D M i + key x (D+2*i)
    else amount x B D M i:= by
  unfold amount
  rw [List.range_succ,List.filter_append,price_append]
  by_cases p:x.index (B+i)≠0 ∧ x.index (M+i)≠0
  · rw [ite_eq_left p]
    simp [price,p.1,p.2]
    all_goals grind
  rw [ite_eq_right p]
  by_cases l:x.index (B+i)=0
  · simp [price,l]
    all_goals grind
  have r:x.index (M+i)=0:=by omega
  simp [price,r]
  all_goals grind

structure Tube (x : Ctrl F P) (B D M L i : Nat) : Prop where
  top : x.index 35=L
  zero : x.index 10=0
  idx : x.index 11=i
  price : x.index 12=D+2*i
  inSlice : x.index 13=B+i
  inChild : x.index 14=M+i

def seekOps : List Atom := [.get 15 13,.get 16 14]
def meterOps : List Atom := [.inc 11,.inc 13,.inc 14]
def pulse := (block seekOps ;;ₚ debit) ;;ₚ block meterOps
def meter := loop (.le 35 11) pulse

theorem pulseRun (sc : Scalars P) (u : Input F P) (a:Tube x B D M L i)
    (hi:49≤M) (low:49≤D) :
    ∃y,Runs sc u pulse x y 13 ∧ Fade x y 10 16 ∧ Tube y B D M L (i+1) ∧
    key y 12=(if x.index (B+i)≠0 ∧ x.index (M+i)≠0 then key x 12 + key x (D+2*i) else key x 12) := by
  let z := after sc x seekOps
  have e : Untouched x z 15 16 :=
    ⟨by intro j s;unfold z;simp only [after,seekOps,act];repeat rw [set_ne _ _ (by omega)],rfl,rfl,rfl⟩
  obtain ⟨y,g,f,c,k⟩:=debitRun sc u (x:=z) (p:=D+2*i) a.price (by omega) a.zero
  have l:z.index 15=x.index (B+i):=by change x.index (x.index 13)=_;rw [a.inSlice]
  have r:z.index 16=x.index (M+i):=by
    change (setI x 15 (x.index (x.index 13))).index (x.index 14)=_
    rw [a.inChild,set_ne _ _ (by omega)]
  rw [l,r] at k
  let b:=after sc y meterOps
  have m:Untouched y b 11 14 :=
    ⟨by intro j s;unfold b;simp only [after,meterOps,act];repeat rw [set_ne _ _ (by omega)],rfl,rfl,rfl⟩
  have k' : Fade x y 12 16:=((Fade.fromSmall e).span (by decide) (by decide)).trans
    (f.span (by decide) (by decide))
  refine ⟨_,((straight sc u x seekOps).seq g).seq (straight sc u y meterOps),
    (k'.span (by decide) (by decide)).trans ((Fade.fromSmall m).span (by decide) (by decide)),
    ⟨(k'.same _ (by decide)).trans a.top,(k'.same _ (by decide)).trans a.zero,
      ?_,?_,?_,?_⟩,k⟩
  · change y.index 11+1=_;rw [k'.same _ (by decide),a.idx]
  · change y.index 12=_;omega
  · change y.index 13+1=_;rw [f.same _ (by decide),e.same _ (by decide),a.inSlice,Nat.add_assoc]
  change y.index 14+1=_;rw [f.same _ (by decide),e.same _ (by decide),a.inChild,Nat.add_assoc]

theorem meterRun (sc:Scalars P) (u:Input F P) (a:Tube x B D M L 0)
    (h:49≤B) (hi:49≤M) (low:49≤D) (zero:key x 12=0) :
    ∃y,Runs sc u meter x y (L*15+1) ∧ Fade x y 10 16 ∧ key y 12=amount x B D M L := by
  let I (i:Nat) (z:Ctrl F P):= Tube z B D M L i ∧ Fade x z 10 16 ∧ key z 12=amount x B D M i
  have init:I 0 x:=⟨a,Fade.start _ _ _,zero⟩
  have step (i) (li:i<L) (y:Ctrl F P) (m:I i y) :
      ¬test y (.le 35 11) ∧ ∃z,Runs sc u pulse y z 13 ∧ I (i+1) z:=by
    obtain ⟨z,run,f,c,e⟩:=pulseRun sc u m.1 hi low
    refine ⟨?_,_,run,c,m.2.1.trans f,?_⟩
    · rw [test,m.1.top,m.1.idx];omega
    rw [e,m.2.1.same (B+i) (by omega),m.2.1.same (M+i) (by omega),
      m.2.1.keyEq (k:=D+2*i) (by omega),m.2.2,nextAmount]
  have done (y) (m:I L y):test y (.le 35 11):=by rw [test,m.1.top,m.1.idx];omega
  obtain ⟨y,g,_,f,p⟩:=iterate I init step done
  exact ⟨_,g,f,p⟩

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


open PortSwing (Point plusRun read)
def measureInit : List Atom := zeroPair ++ [.lit 10 0,.lit 11 0,.mov 12 38,.mov 13 41,.mov 14 28]
def measure := block measureInit ;;ₚ meter
def addHead := (block [.mov 12 27] ;;ₚ hop 12 30 2) ;;ₚ block addPair
def weigh := measure ;;ₚ addHead

theorem measureRun (sc:Scalars P) (u:Input F P)
    (bits:x.index 41=B) (raw:x.index 38=D) (mask:x.index 28=M) (top:x.index 35=L)
    (h:49≤B) (hi:49≤M) (low:49≤D) :
    ∃y,Runs sc u measure x y (L*15+8) ∧ Fade x y 10 16 ∧ key y 12=amount x B D M L := by
  let v:=after sc x measureInit
  have f:Fade x v 10 16 := by
    refine ⟨?_,?_,rfl,rfl⟩
    · intro i g
      simp [v,measureInit,zeroPair,after,act,setI,setV,put,show i≠10 by omega,show i≠11 by omega,
        show i≠12 by omega,show i≠13 by omega,show i≠14 by omega]
    intro i g
    simp [v,measureInit,zeroPair,after,act,setI,setV,put,Adr.atReg,show i≠12 by omega,show i≠13 by omega]
  have a:Tube v B D M L 0:=⟨top,rfl,rfl,raw,bits,mask⟩
  have e:key v 12=0:=by
    change (⟨x.value 12-x.value 12,x.value 13-x.value 13⟩:Lex P)=⟨0,0⟩
    congr 1 <;> grind
  obtain ⟨y,r,q,k⟩:=meterRun sc u a h hi low e
  refine ⟨_,((straight sc u x measureInit).seq r).mono (by change 7+_≤_;omega),f.trans q,?_⟩
  rw [k,amount,amount]
  have fn : (fun j=>key v (D+2*j))=(fun j=>key x (D+2*j)):=
    funext (fun j=>f.keyEq (by omega))
  rw [fn]
  apply congrArg
  apply List.filter_congr
  intro i _
  rw [f.same _ (by omega),f.same _ (by omega)]

def offset (r a b m : Nat) := block [.mov r a] ;;ₚ hop r b m
def fetch (r a b : Nat) := offset r a b 1 ;;ₚ block [.get r r]

theorem offsetRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) (r a b m:Nat)
    (ne:r≠b) (lo:r≠11) (hi:b≠11) :
    ∃y,Runs sc u (offset r a b m) x y (x.index b*(m+3)+3) ∧ Point x y r ∧
      y.index r=x.index a+x.index b*m := by
  obtain ⟨y,g,q,k⟩:=plusRun sc u (setI x r (x.index a)) r b m ne lo hi
  rw [set_ne _ _ ne.symm] at g
  rw [set_eq,set_ne _ _ ne.symm] at k
  refine ⟨_,((straight sc u x [.mov r a]).seq g).mono (by change 1+_≤_;omega),?_,k⟩
  exact ⟨fun i a b=>(q.same _ a b).trans (set_ne _ _ b),q.field,q.val,q.res⟩

theorem fetchRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) (r a b:Nat)
    (ne:r≠b) (lo:r≠11) (hi:b≠11) (floor:49≤x.index a) (safe:r<49) :
    ∃y,Runs sc u (fetch r a b) x y (x.index b*4+4) ∧ Point x y r ∧
      y.index r=x.index (x.index a+x.index b) := by
  obtain ⟨v,h,f,e⟩:=offsetRun sc u x r a b 1 ne lo hi
  obtain ⟨y,g,q,k⟩:=read sc u v r
  rw [e,Nat.mul_one,f.same _ (by omega) (by omega)] at k
  exact ⟨_,(h.seq g).mono (by omega),f.trans q,k⟩

theorem weighRun (sc:Scalars P) (u:Input F P)
    (bits:x.index 41=B) (raw:x.index 38=D) (mask:x.index 28=M) (top:x.index 35=L)
    (head:x.index 27=H) (tip:x.index 30=T)
    (h:49≤B) (hi:49≤M) (low:49≤D) (valid:49≤H) (s:T<N) (l:L≤N) :
    ∃y,Runs sc u weigh x y (20*N+15) ∧ Fade x y 10 16 ∧
      key y 12=key x (H+2*T)+amount x B D M L := by
  obtain ⟨v,g,f,m⟩:=measureRun sc u bits raw mask top h hi low
  obtain ⟨b,r,p,a⟩:=offsetRun sc u v 12 27 30 2 (by decide) (by decide) (by decide)
  rw [f.same 30 (by decide),tip] at r
  rw [f.same 27 (by decide),head,f.same 30 (by decide),tip,Nat.mul_comm T] at a
  obtain ⟨z,t,e,_,u₀⟩:=addRun sc u a (by omega)
  have w : Fade v b 10 16:=⟨fun j h=>p.same j (by omega) (by omega),fun j _=>congrFun p.val j,p.field,p.res⟩
  have same (j):key b j=key v j:=by rw [key,key,p.val]
  rw [same,same,m,f.keyEq (by omega)] at u₀
  exact ⟨_,(g.seq (r.seq t)).mono (by omega),
    (f.trans w).trans (e.span (by decide) (by decide)),u₀.trans (by grind)⟩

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


def takes (x:Ctrl F P) (M S H T i:Nat) :=
  x.index (M+i)≠0 ∧ (i=T ∨ x.index (S+i)≠0) ∧ key x (H+2*i)=key x 12

def identical (a b : Adr) (p q : Cmd) := fork (.cost a b) (fork (.cost b a) p q) q
def comparePrice := identical (.ptr 12) (.reg 12)
  (identical (.ptr 13) (.reg 13) (block [.mov 20 11]) (block [])) (block [])
def ifChosen := fork (.le 18 10) (block [])
  (equal 11 30 comparePrice (fork (.le 19 10) (block []) comparePrice))

variable [Std.IsLinearOrder P] [DecidableEq P]
theorem sameLeft {p q:Cmd} {a b:Adr}
    (eq:x.value (a.atReg x.index)=x.value (b.atReg x.index))
    (ok:Runs sc u p x y n) : Runs sc u (identical a b p q) x y (n+2):=
  Runs.yes (d:=.cost a b) (by rw [test,eq]; grind)
    (Runs.yes (d:=.cost b a) (by rw [test,eq];grind) ok q) q
theorem sameRight {p q:Cmd} {a b:Adr}
    (ne:x.value (a.atReg x.index)≠x.value (b.atReg x.index))
    (ok:Runs sc u q x y n) : Runs sc u (identical a b p q) x y (n+3):=by
  by_cases h:test x (.cost a b)
  · apply Runs.yes h _ q
    apply Runs.no (d:=.cost b a) _ ok p
    intro h'
    rw [test] at h h'
    apply ne;grind
  exact (Runs.no h ok (fork (.cost b a) p q)).mono (by omega)

theorem compareRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P)
    (fst:x.index 12=p) (snd:x.index 13=p+1) :
    Runs sc u comparePrice x (if key x p=key x 12 then setI x 20 (x.index 11) else x) 6:=by
  by_cases l:x.value p=x.value 12
  · have a:x.value ((Adr.ptr 12).atReg x.index)=x.value ((Adr.reg 12).atReg x.index):=by
      simpa only [Adr.atReg,fst] using! l
    by_cases r:x.value (p+1)=x.value 13
    · have e:key x p=key x 12:=by rw [key,key,l,r]
      rw [ite_eq_left e]
      have b:x.value ((Adr.ptr 13).atReg x.index)=x.value ((Adr.reg 13).atReg x.index):=by
        simpa only [Adr.atReg,snd] using! r
      exact (sameLeft (q:=block []) a (sameLeft (q:=block []) b
        (straight sc u x [.mov 20 11]))).mono (by decide)
    have e:key x p≠key x 12:=fun h=>r (congrArg Lex.aux h)
    rw [ite_eq_right e]
    have b:x.value ((Adr.ptr 13).atReg x.index)≠x.value ((Adr.reg 13).atReg x.index):=by
      simpa only [Adr.atReg,snd] using! r
    exact (sameLeft (q:=block []) a (sameRight (p:=block [.mov 20 11]) b (Runs.skip sc u x))).mono (by decide)
  have e:key x p≠key x 12:=fun h=>l (congrArg Lex.main h)
  rw [ite_eq_right e]
  have a:x.value ((Adr.ptr 12).atReg x.index)≠x.value ((Adr.reg 12).atReg x.index):=by
    simpa only [Adr.atReg,fst] using! l
  exact (sameRight (p:=identical (.ptr 13) (.reg 13) (block [.mov 20 11]) (block [])) a
    (Runs.skip sc u x)).mono (by decide)

theorem chooseRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P)
    (fst:x.index 12=p) (snd:x.index 13=p+1) (zero:x.index 10=0) :
    ∃y,Runs sc u ifChosen x y 13 ∧ Untouched x y 20 20 ∧
      y.index 20=(if x.index 18≠0 ∧ (x.index 11=x.index 30 ∨ x.index 19≠0) ∧
        key x p=key x 12 then x.index 11 else x.index 20) := by
  by_cases a:x.index 18=0
  · have c:test x (.le 18 10):=by rw [test,a];omega
    exact ⟨x,(Runs.yes c (Runs.skip sc u x) (equal 11 30 comparePrice
      (fork (.le 19 10) (block []) comparePrice))).mono (by decide),
      ⟨fun _ _=>rfl,rfl,rfl,rfl⟩,by simp [a]⟩
  have c:¬test x (.le 18 10):=by rw [test,zero];omega
  let b:=fork (.le 19 10) (block []) comparePrice
  by_cases h:x.index 11=x.index 30 ∨ x.index 19≠0
  · have g:=compareRun sc u x fst snd
    have e:Runs sc u (equal 11 30 comparePrice b) x
        (if key x p=key x 12 then setI x 20 (x.index 11) else x) 11:=by
      by_cases v:x.index 11=x.index 30
      · exact (Runs.eq v g b).mono (by decide)
      exact Runs.ne v (Runs.no (d:=.le 19 10) (by rw [test,zero];omega) g (block [])) comparePrice
    refine ⟨_,Runs.no c e (block []),?_,?_⟩
    · split
      · exact ⟨fun _ l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
      exact ⟨fun _ _=>rfl,rfl,rfl,rfl⟩
    by_cases same:key x p=key x 12
    · rw [ite_eq_left same,set_eq,ite_eq_left ⟨a,h,same⟩]
    rw [ite_eq_right same,ite_eq_right (fun e=>same e.2.2)]
  have g:Runs sc u b x x 1:=Runs.yes (d:=.le 19 10) (by rw [test,zero];omega) (Runs.skip _ _ _) comparePrice
  exact ⟨x,(Runs.no c (Runs.ne (i:=11) (j:=30) (fun v=>h (.inl v)) g comparePrice)
    (block [])).mono (by decide),⟨fun _ _=>rfl,rfl,rfl,rfl⟩,
    (ite_eq_right (fun e=>h e.2.1)).symm⟩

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

variable [Std.IsLinearOrder P] [DecidableEq P]

structure Focus (x:Ctrl F P) (M S H T N i:Nat) : Prop where
  dim:x.index 1=N
  tip:x.index 30=T
  zero:x.index 10=0
  scan:x.index 11=i
  lead:x.index 12=H+2*i
  echo:x.index 13=H+2*i+1
  bits:x.index 14=M+i
  routes:x.index 15=S+i

def snapOps : List Atom := [.get 18 14,.get 19 15]
def flowOps : List Atom := [.inc 11,.inc 12,.inc 12,.inc 13,.inc 13,.inc 14,.inc 15]
def chooseAt := (block snapOps ;;ₚ ifChosen) ;;ₚ block flowOps
def spot := loop (.le 1 11) chooseAt

theorem Focus.move (a:Focus x M S H T N i)
    (eq:∀j,j<18∨20<j→y.index j=x.index j) : Focus y M S H T N i :=
  ⟨(eq _ (by decide)).trans a.dim,(eq _ (by decide)).trans a.tip,
    (eq _ (by decide)).trans a.zero,(eq _ (by decide)).trans a.scan,
    (eq _ (by decide)).trans a.lead,(eq _ (by decide)).trans a.echo,
    (eq _ (by decide)).trans a.bits,(eq _ (by decide)).trans a.routes⟩

theorem flowRun (sc:Scalars P) (u:Input F P) (a:Focus x M S H T N i) :
    ∃y,Runs sc u (block flowOps) x y 7 ∧ Untouched x y 11 15 ∧ Focus y M S H T N (i+1) := by
  refine ⟨_,straight sc u x flowOps,
    ⟨by intro j l;simp only [flowOps,after,act]; repeat rw [set_ne _ _ (by omega)],
      rfl,rfl,rfl⟩,a.dim,a.tip,a.zero,?_,?_,?_,?_,?_⟩
  · change x.index 11+1=_;rw [a.scan]
  · change x.index 12+1+1=_;rw [a.lead];omega
  · change x.index 13+1+1=_;rw [a.echo];omega
  · change x.index 14+1=_;rw [a.bits];omega
  change x.index 15+1=_;rw [a.routes];omega

theorem chooseAtRun (sc:Scalars P) (u:Input F P)
    (a:Focus x M S H T N i) (lo:49≤S) (e:takes x M S H T i ↔ i=K) :
    ∃y,Runs sc u chooseAt x y 22 ∧ Untouched x y 11 20 ∧ Focus y M S H T N (i+1) ∧
      y.index 20=(if i=K then i else x.index 20) := by
  let z:=after sc x snapOps
  have f:Untouched x z 18 19:=by
    exact ⟨by intro j q;unfold z;simp only [snapOps,after,act];repeat rw [set_ne _ _ (by omega)],
      rfl,rfl,rfl⟩
  have b:Focus z M S H T N i:=a.move (fun _ h=>f.same _ (by omega))
  obtain ⟨v,g,r,k⟩:=chooseRun sc u z b.lead b.echo b.zero
  have left:z.index 18=x.index (M+i):=by change x.index (x.index 14)=_;rw [a.bits]
  have right:z.index 19=x.index (S+i):=by
    change (setI x 18 (x.index (x.index 14))).index (x.index 15)=_
    rw [a.routes,set_ne _ _ (by omega)]
  have same (j):key z j=key x j:=rfl
  rw [left,right,b.scan,b.tip,same,same,f.same 20 (by decide)] at k
  obtain ⟨y,run,m,n⟩:=flowRun sc u (b.move (fun _ q=>r.same _ (by omega)))
  refine ⟨_,((straight sc u x snapOps).seq g).seq run,⟨?_,m.field.trans (r.field.trans f.field),
    m.val.trans (r.val.trans f.val),m.res.trans (r.res.trans f.res)⟩,n,?_⟩
  · intro j h
    exact (m.same _ (by omega)).trans ((r.same _ (by omega)).trans (f.same _ (by omega)))
  rw [m.same 20 (by decide),k]
  unfold takes at e
  by_cases l:i=K
  · rw [ite_eq_left (e.mpr l),ite_eq_left l]
  rw [ite_eq_right (mt e.mp l),ite_eq_right l]

theorem spotRun (sc:Scalars P) (u:Input F P) (a:Focus x M S H T N 0)
    (lo:49≤S) (hi:49≤M) (target:K<N) (choice:∀i,i<N→(takes x M S H T i ↔ i=K)) :
    ∃y,Runs sc u spot x y (N*24+1) ∧ Untouched x y 11 20 ∧ y.index 20=K:=by
  let I (i:Nat) (z:Ctrl F P):=Focus z M S H T N i ∧ Untouched x z 11 20 ∧ (K<i→z.index 20=K)
  have init:I 0 x:=⟨a,⟨fun _ _=>rfl,rfl,rfl,rfl⟩,fun h=>False.elim ((Nat.not_lt_zero _) h)⟩
  have step (i) (l:i<N) (y:Ctrl F P) (b:I i y) :
      ¬test y (.le 1 11) ∧ ∃z,Runs sc u chooseAt y z 22 ∧ I (i+1) z:=by
    have left (j):key y j=key x j:=by rw [key,key,b.2.1.val]
    have take:takes y M S H T i ↔ i=K:=by
      rw [←choice i l,takes,takes,b.2.1.same (M+i) (by omega),b.2.1.same (S+i) (by omega),left,left]
    obtain ⟨z,r,f,d,e⟩:=chooseAtRun sc u b.1 lo take
    refine ⟨?_,z,r,d,⟨fun _ p=>(f.same _ p).trans (b.2.1.same _ p),
      f.field.trans b.2.1.field,f.val.trans b.2.1.val,f.res.trans b.2.1.res⟩,?_⟩
    · rw [test,b.1.dim,b.1.scan];omega
    intro h
    rw [e]
    split
    · assumption
    exact b.2.2 (by omega)
  have done (y) (b:I N y):test y (.le 1 11):=by rw [test,b.1.dim,b.1.scan];omega
  obtain ⟨y,r,_,f,e⟩:=iterate I init step done
  exact ⟨y,r,f,e target⟩

def seedOps : List Atom :=
  [.lit 10 0,.lit 11 0,.mov 12 27,.mov 13 27,.inc 13,.mov 14 28,.mov 15 31]
def seek := block seedOps ;;ₚ spot

theorem seekRun (sc:Scalars P) (u:Input F P) (dim:x.index 1=N)
    (a:x.index 27=H) (b:x.index 28=M) (c:x.index 30=T) (d:x.index 31=S)
    (lo:49≤S) (hi:49≤M) (target:K<N) (choice:∀i,i<N→(takes x M S H T i ↔ i=K)) :
    ∃y,Runs sc u seek x y (N*24+8) ∧ Untouched x y 10 20 ∧ y.index 20=K:=by
  let z:=after sc x seedOps
  have f:Untouched x z 10 15:=
    ⟨by intro j p;unfold z;simp only [seedOps,after,act];repeat rw [set_ne _ _ (by omega)],rfl,rfl,rfl⟩
  have h:Focus z M S H T N 0:=⟨dim,c,rfl,rfl,a,congrArg (·+1) a,b,d⟩
  have take (i) (li:i<N):takes z M S H T i ↔ i=K:=by
    rw [←choice i li,takes,takes,f.same (M+i) (by omega),f.same (S+i) (by omega)]
    rfl
  obtain ⟨y,r,m,e⟩:=spotRun sc u h lo hi target take
  exact ⟨_,((straight sc u x seedOps).seq r).mono (by change 7+_≤_;omega),
    ⟨fun _ p=>(m.same _ (by omega)).trans (f.same _ (by omega)),m.field.trans f.field,
      m.val.trans f.val,m.res.trans f.res⟩,e⟩

#print axioms Fade.trans
#print axioms Fade.start
#print axioms Fade.fromSmall
#print axioms Fade.span
#print axioms Fade.keyEq
#print axioms addRun
#print axioms debitRun
#print axioms nextAmount
#print axioms pulseRun
#print axioms meterRun
#print axioms measureRun
#print axioms offsetRun
#print axioms fetchRun
#print axioms weighRun
#print axioms sameLeft
#print axioms sameRight
#print axioms compareRun
#print axioms chooseRun
#print axioms Focus.move
#print axioms flowRun
#print axioms chooseAtRun
#print axioms spotRun
#print axioms seekRun
end PortDoorExec
