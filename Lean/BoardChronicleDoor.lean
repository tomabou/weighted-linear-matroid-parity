import BoardChronicleRelay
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
open ForestLine.Executable (Book)
open PortArm (limit)
set_option linter.unusedSimpArgs false
variable {book:Book P}


def lead := block [.mov 13 12,.mov 16 12,.mov 17 12] ;;ₚ
  hop 13 1 2 ;;ₚ hop 16 22 2 ;;ₚ hop 17 24 2

def lock : List Atom := [.get 14 16,.inc 14,.inc 14,.save 14 22,.inc 13,.lit 15 0]

structure Gate (x y:Ctrl F P) (T N i:Nat) : Prop where
  keep : ∀k,k<11 ∨ 17<k → k≠owner T N i+2 → y.index k=x.index k
  saved : y.index (owner T N i+2)=x.index 22
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem leadRun (sc:Scalars P) (u:Input F P) (base:x.index 12=T) (dim:x.index 1=N)
    (child:x.index 22=i) (gate:x.index 24=j) (fit:i<N) (room:j<N) :
    ∃y,Runs sc u lead x y (15*N+9) ∧ Untouched x y 11 17 ∧
      y.index 13=owner T N 0 ∧ y.index 16=slot T i ∧ y.index 17=slot T j := by
  let v:=after sc x [.mov 13 12,.mov 16 12,.mov 17 12]
  have r:Runs sc u (block [.mov 13 12,.mov 16 12,.mov 17 12]) x v 3:=straight sc u _ _
  have p:=hopRun sc u v 13 1 2 (by decide) (by decide) (by decide)
  rw [show v.index 1=N by simp [v,after,act,setI,put,dim]] at p
  let b:=jumped v 13 2 N
  have q:=hopRun sc u b 16 22 2 (by decide) (by decide) (by decide)
  rw [show b.index 22=i by simp [b,v,jumped,after,act,setI,put,child]] at q
  let c:=jumped b 16 2 i
  have f:=hopRun sc u c 17 24 2 (by decide) (by decide) (by decide)
  rw [show c.index 24=j by simp [c,b,v,jumped,after,act,setI,put,gate]] at f
  let y:=jumped c 17 2 j
  refine ⟨y,(r.seq (p.seq (q.seq f))).mono (by omega),⟨?_,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro k h
    simp only [y,c,b,v,jumped,after,act]
    repeat rw [set_ne _ _ (by omega)]
  all_goals simp [y,c,b,v,jumped,after,act,setI,put,base,owner,slot,Nat.mul_comm]

theorem lockRun (sc:Scalars P) (u:Input F P) (low:26<T)
    (dim:x.index 1=N) (base:x.index 13=owner T N 0) (old:x.index 16=slot T i)
    (new:x.index 17=slot T j) (ptr:x.index (slot T i)=owner T N k) :
    ∃y,Runs sc u (block lock) x y 6 ∧ Walker y T N 0 i j ∧ Gate x y T N k := by
  let y:=after sc x lock
  have r:Runs sc u (block lock) x y 6:=straight sc u _ _
  have top:26<owner T N k+2:=by unfold owner;omega
  have mid:26<owner T N k:=by unfold owner;omega
  refine ⟨y,r,⟨?_,?_,?_,?_,?_⟩,?_,?_,rfl,rfl,rfl⟩
  · rfl
  · simp [y,lock,after,act,setI,put,old,ptr,dim,show 1≠owner T N k+2 by omega]
  · simp [y,lock,after,act,setI,put,old,ptr,show 16≠owner T N k+2 by omega]
  · simp [y,lock,after,act,setI,put,old,new,ptr,show 17≠owner T N k+2 by omega]
  · simp [y,lock,after,act,setI,put,old,ptr,base,show 13≠owner T N k+2 by omega]
  · intro l a b
    simp [y,lock,after,act,old,ptr,setI,put,b,show l≠13 by omega,show l≠14 by omega,show l≠15 by omega]
  simp [y,lock,after,act,setI,put,old,ptr,show owner T N k+2≠13 by omega,
    show owner T N k+2≠15 by omega]


#print axioms leadRun
#print axioms lockRun
end PortUnary
