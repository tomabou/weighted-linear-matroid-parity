import BoardChronicleAccess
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


def Branch (x:Ctrl F P) (resp:Response) : Prop :=
  match resp with
  | .fuse => True
  | .swing _ _ => x.index 25=x.index 26
  | .scrub _ _ => x.index 25≠x.index 26

def shade (pos:Bool) := if pos then 0 else 2

def choose (child:Nat) :=
  equal 25 26 (block [.mov 22 child,.mov 24 20]) (block [.mov 22 20,.mov 24 child])

theorem chooseRun (sc:Scalars P) (u:Input F P)
    (high:26<C) (child:x.index C=i) (root:x.index 23=j)
    (gate:x.index 20=s.desk.s.entry i) (flag:x.index 25=encode (s.mark (s.desk.s.g.block i)))
    (name:x.index 26=i+1) (pos:x.index 18=shade (s.desk.s.g.pos i)) (one:x.index 19=1)
    (align:s.desk.s.g.pos (s.desk.s.entry i)=s.desk.s.g.pos i) :
    ∃y,Runs sc u (choose C) x y 5 ∧ Quiet x y ∧ y.index 12=x.index 12 ∧ Branch y (mode s i j) ∧ Screen y s.desk (mode s i j) := by
  let a:=after sc x [.mov 22 C,.mov 24 20]
  let b:=after sc x [.mov 22 20,.mov 24 C]
  have p:Runs sc u (block [.mov 22 C,.mov 24 20]) x a 2:=straight sc u _ _
  have q:Runs sc u (block [.mov 22 20,.mov 24 C]) x b 2:=straight sc u _ _
  have ra:Quiet x a:=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro l h
    simp only [a,after,act];repeat rw [set_ne _ _ (by omega)]
  have rb:Quiet x b:=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro l h
    simp only [b,after,act];repeat rw [set_ne _ _ (by omega)]
  unfold mode
  cases mark:s.mark (s.desk.s.g.block i) with
  | none =>
    have left:x.index 25=0:=by rw [flag,mark];rfl
    have ne:x.index 25≠x.index 26:=by omega
    refine ⟨_,Runs.ne ne q _,rb,rfl,True.intro,?_,fun miss=>False.elim (miss rfl)⟩
    simp [b,after,act,setI,put,left]
  | some d =>
    have left:x.index 25=d+1:=by rw [flag,mark];rfl
    by_cases same:d=i
    · have eq:x.index 25=x.index 26:=by omega
      simp only [ite_eq_left same]
      refine ⟨_,(Runs.eq eq p _).mono (by decide),ra,rfl,eq,?_,?_⟩
      · simp [a,after,act,setI,put,left]
      intro _
      refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
      · exact (show a.index 22=i by simp [a,after,act,setI,put,child])
      · exact (show a.index 23=j by simp [a,after,act,setI,put,root])
      · exact (show a.index 24=s.desk.s.entry i by simp [a,after,act,setI,put,gate])
      · cases h:s.desk.s.g.pos i <;>
          simp [a,after,act,setI,put,pos,cue,send,PortChart.Exit.Sweeper.Driver.tag,h,shade]
      simp [a,after,act,setI,put,one]
    have ne:x.index 25≠x.index 26:=by omega
    simp only [ite_eq_right same]
    refine ⟨_,Runs.ne ne q _,rb,rfl,ne,?_,?_⟩
    · simp [b,after,act,setI,put,left]
    intro _
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · exact (show b.index 22=s.desk.s.entry i by simp [b,after,act,setI,put,gate])
    · exact (show b.index 23=j by simp [b,after,act,setI,put,root])
    · exact (show b.index 24=i by simp [b,after,act,setI,put,child,show C≠22 by omega])
    · cases h:s.desk.s.g.pos i <;>
        simp [b,after,act,setI,put,pos,cue,send,PortChart.Exit.Sweeper.Driver.tag,align,h,shade]
    simp [b,after,act,setI,put,one]

def check (k:Nat) := block [.get 13 k,.inc 13,.get 14 13]

theorem checkRun (sc:Scalars P) (u:Input F P) (d:Directory T N x m.s)
    (low:26<T) (addr:x.index k=slot T i) (fit:i<N) :
    ∃y,Runs sc u (check k) x y 3 ∧ Quiet x y ∧ y.index 12=x.index 12 ∧
      y.index 15=x.index 15 ∧ y.index 16=x.index 16 ∧
      y.index 13=owner T N (m.s.g.block i)+1 ∧
      y.index 14=pointer T (m.s.prev (m.s.g.block i)) := by
  let v:=after sc x [.get 13 k,.inc 13,.get 14 13]
  have p:Runs sc u (check k) x v 3:=straight sc u x _
  have a:=d.slots.addr i fit
  have inN:=d.slots.bounded i fit
  have b:=d.links.prev _ inN
  have ne:owner T N (m.s.g.block i)+1≠13:=by unfold owner;omega
  refine ⟨v,p,⟨?_,rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩
  · intro n q
    simp only [v,after,act];repeat rw [set_ne _ _ (by omega)]
  all_goals simp [v,after,act,setI,put,addr,a,b,ne]


#print axioms chooseRun
#print axioms checkRun
end PortUnary
