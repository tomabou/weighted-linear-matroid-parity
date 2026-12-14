import BoardChronicleChoice
namespace PortUnary
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)

local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (Directory slot owner pointer)
open PortArm.Donor (Tagged bank)
open PortRoster.Stem (encode)
open ForestLine.Executable.Desk (Response)
open PortChart.Exit.Chronicle (send)
variable {o:Response} {mark:Nat→Option Nat} {z:Ctrl F P} {B C:Nat}
set_option linter.unusedSimpArgs false

def read := block [.inc 13,.get 20 13,.inc 13,.get 17 13,.mov 21 12] ;;ₚ
  hop 21 1 8 ;;ₚ hop 21 17 1

theorem readRun (sc:Scalars P) (u:Input F P) (d:Directory T N x m.s)
    (low:26<T) (base:x.index 12=T) (dim:x.index 1=N) (fit:i<N)
    (addr:x.index 13=owner T N (m.s.g.block i)+1) :
    ∃y,Runs sc u read x y (15*N+9) ∧ Quiet x y ∧ y.index 12=T ∧ y.index 20=m.s.entry i ∧
      y.index 21=bank T N+m.s.g.block i := by
  let v:=after sc x [.inc 13,.get 20 13,.inc 13,.get 17 13,.mov 21 12]
  have prep:Runs sc u (block [.inc 13,.get 20 13,.inc 13,.get 17 13,.mov 21 12]) x v 5:=
    straight sc u _ _
  have inN:=d.slots.bounded i fit
  have mrow:=d.links.gate _ inN
  have mid:=d.links.name _ inN
  have ge:26<owner T N (m.s.g.block i):=by unfold owner;omega
  have id:v.index 17=m.s.g.block i:=by
    simp [v,after,act,setI,put,addr,show owner T N (m.s.g.block i)+3≠13 by omega,
      show owner T N (m.s.g.block i)+3≠20 by omega,mid]
  have gate:v.index 20=m.s.entry i:=by
    simp [v,after,act,setI,put,addr,show owner T N (m.s.g.block i)+2≠13 by omega,
      mrow,ForestLine.Executable.Book.entry]
  have left:=hopRun sc u v 21 1 8 (by decide) (by decide) (by decide)
  rw [show v.index 1=N by simp [v,after,act,setI,put,dim]] at left
  let b:=jumped v 21 8 N
  have right:=hopRun sc u b 21 17 1 (by decide) (by decide) (by decide)
  rw [show b.index 17=m.s.g.block i by simp [b,jumped,setI,put,id]] at right
  let y:=jumped b 21 1 (m.s.g.block i)
  refine ⟨y,(prep.seq (left.seq right)).mono (by omega),⟨?_,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro k h
    simp only [y,b,v,jumped,after,act]
    repeat rw [set_ne _ _ (by omega)]
  · exact base
  · simp [y,b,jumped,setI,put,gate]
  simp [y,b,v,jumped,after,act,setI,put,base,bank,Nat.mul_comm]

theorem Quiet.tagged (h:Quiet x y) (low:26<T) (prior:Tagged T N x mark) :
    Tagged T N y mark := by
  intro k m
  rw [h.keep low (by unfold bank;omega)]
  exact prior k m

theorem Quiet.directory (h:Quiet x y) (low:26<T) (prior:Directory T N x m.s) :
    Directory T N y m.s := prior.copy fun _ j _=>h.keep low j


#print axioms readRun
#print axioms Quiet.tagged
#print axioms Quiet.directory

def stage (C R f:Nat) := read ;;ₚ
  block [.get 25 21,.mov 26 C,.inc 26,.mov 23 R,.lit 18 f,.lit 19 1] ;;ₚ choose C

theorem stageRun (sc:Scalars P) (u:Input F P) (d:Directory T N x s.desk.s)
    (t:Tagged T N x s.mark) (low:26<T) (base:x.index 12=T) (dim:x.index 1=N)
    (fit:i<N) (addr:x.index 13=owner T N (s.desk.s.g.block i)+1)
    (hC:26<C) (hR:26<R) (child:x.index C=i) (root:x.index R=j)
    (pos:a=shade (s.desk.s.g.pos i)) (align:s.desk.s.g.pos (s.desk.s.entry i)=s.desk.s.g.pos i) :
    ∃y,Runs sc u (stage C R a) x y (15*N+20) ∧ Quiet x y ∧ y.index 12=T ∧ Branch y (mode s i j) ∧ Screen y s.desk (mode s i j) := by
  obtain ⟨y,p,q,bt,g,ptr⟩:=readRun (m:=s.desk) sc u d low base dim fit addr
  have get:=q.tagged low t _ (d.slots.bounded i fit)
  have c:(y.index C)=i:=(q.same C (by omega)).trans child
  have r:(y.index R)=j:=(q.same R (by omega)).trans root
  let v:=after sc y [.get 25 21,.mov 26 C,.inc 26,.mov 23 R,.lit 18 a,.lit 19 1]
  have prep:Runs sc u (block [.get 25 21,.mov 26 C,.inc 26,.mov 23 R,.lit 18 a,.lit 19 1]) y v 6:=
    straight sc u _ _
  have rest:Quiet y v:=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro l h
    simp only [v,after,act];repeat rw [set_ne _ _ (by omega)]
  have prepared:∃z,Runs sc u (choose C) v z 5 ∧ Quiet v z ∧ z.index 12=v.index 12 ∧ Branch z (mode s i j) ∧ Screen z s.desk (mode s i j):=by
    apply chooseRun sc u hC ((rest.same C (by omega)).trans c) _ _ _ _ _ _ align
    all_goals simp [v,after,act,setI,put,pos,c,g,ptr,get,r,
      show C≠25 by omega,show R≠25 by omega,show R≠26 by omega]
  obtain ⟨z,endRun,final,key,out⟩:=prepared
  exact ⟨z,(p.seq (prep.seq endRun)).mono (by omega),q.trans (rest.trans final),key.trans bt,out⟩

theorem pointerEq (low:26<T) (p:Option Nat) :
    pointer T p=slot T i ↔ p=some i := by
  cases p <;> simp [pointer,slot] <;> omega


#print axioms stageRun
#print axioms pointerEq
end PortUnary
