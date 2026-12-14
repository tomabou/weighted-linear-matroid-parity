import PortArmRoster
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Capture old donor labels into a reset-safe, interleaved stream,
encoded by raw indices repeated twice. Emitting a zero code is
impossible, even when the arm itself is occupied. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open PortChart.Exit.Sweeper.Evict (roster pick pairs)
open PortRoster.Stem (encode)
namespace Donor
variable {tag : Nat→Option Nat} {keys ds : List Nat} {seat : Option Nat} {a d : Nat}
open StencilPivotQueue (words)
def bank (T N : Nat) := T+8*N
def head (T N : Nat) := T+9*N
def last (T N : Nat) := T+11*N+1
def Tagged (T N : Nat) (x : Ctrl F P) (tag : Nat→Option Nat) :=
  ∀ k,k<N→x.index (bank T N+k)=encode (tag k)

def next (tag : Nat→Option Nat) (keys : List Nat) (k : Nat) (seat : Option Nat) (i : Nat) :=
  if i=k then seat else if i∈keys then none else tag i

theorem push {o : Option Nat} (old : words (tape x) A (pairs ds))
    (atEnd : ∀ d,o=some d→x.index (A+2*ds.length)=d ∧ x.index (A+2*ds.length+1)=d) :
    words (tape x) A (pairs (ds++o.toList)) := by
  induction ds generalizing A with
  | nil =>
    cases o with
    | none => trivial
    | some d =>
      have eq := atEnd _ rfl
      exact ⟨eq.1,eq.2,True.intro⟩
  | cons e es ih =>
    refine ⟨old.1,old.2.1,ih old.2.2 ?_⟩
    intro d eq
    rw [show A+2+2*es.length=A+2*(e::es).length by simp;omega]
    exact atEnd d eq

theorem extend (tag : Nat→Option Nat) (keys : List Nat) (i : Nat) :
    roster tag keys (i+1)=roster tag keys i++(pick tag keys i).toList := by
  unfold roster
  rw [List.range_succ,List.filterMap_append];cases h : pick tag keys i <;> simp [h]

structure Sent (x y : Ctrl F P) (A : Nat) (o : Option Nat) : Prop where
  ptr : y.index 14=A+2*o.toList.length
  wrote : ∀ d,o=some d→y.index A=d ∧ y.index (A+1)=d
  keep : ∀ j,j≠14→j≠17→j<A ∨ A+2*o.toList.length≤j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Sent.none (h : x.index 14=A) : Sent x x A none :=
  ⟨h,fun _ e=>by contradiction,fun _ _ _ _=>rfl,rfl,rfl,rfl⟩

def output : List Atom := [.dec 17,.save 14 17,.inc 14,.save 14 17,.inc 14]
def send := fork (.le 16 11) skip (fork (.le 17 11) skip (block output))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem emit (sc : Scalars P) (u : Input F P) (hi : 37≤A)
    (ptr : x.index 14=A) (old : x.index 17=d+1) :
    ∃ y,Runs sc u (block output) x y 5 ∧ Sent x y A (some d) := by
  let z := setI x 17 d
  let v := setI z A d
  let w := setI v 14 (A+1)
  let r := setI w (A+1) d
  let y := setI r 14 (A+2)
  have start : act sc x (.dec 17)=z := by rw [act,old];rfl
  have key : z.index 14=A := ptr
  have put : act sc z (.save 14 17)=v := by rw [act,key];rfl
  have bump : act sc v (.inc 14)=w := by
    rw [act,show v.index 14=A from (set_ne _ _ (by omega)).trans key]
  have val : w.index 17=d := (set_ne _ _ (by decide)).trans
    ((set_ne _ _ (by omega)).trans (set_eq _ _ _))
  have two : act sc w (.save 14 17)=r := by rw [act,val];rfl
  have end' : act sc r (.inc 14)=y := by
    rw [act,show r.index 14=A+1 from (set_ne _ _ (by omega)).trans (set_eq _ _ _)]
  have run := straight sc u x output
  simp only [output,after,start,put,bump,two,end'] at run
  refine ⟨y,run,rfl,?_,?_,rfl,rfl,rfl⟩
  · intro e eq
    cases eq
    unfold y r w v
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_eq,set_ne _ _ (by omega),set_eq]
    exact ⟨rfl,rfl⟩
  intro j l m n
  change j<A ∨ A+2≤j at n
  unfold y r w v z
  rw [set_ne _ _ l,set_ne _ _ (by omega),set_ne _ _ l,set_ne _ _ (by omega),set_ne _ _ m]

theorem sendRun (sc : Scalars P) (u : Input F P) (hi : 37≤A) (ptr : x.index 14=A)
    (clear : x.index 11=0) (arm : x.index 16=(decide (i∈keys)).toNat)
    (old : x.index 17=encode (tag i)) :
    ∃ y,Runs sc u send x y 9 ∧ Sent x y A (pick tag keys i) := by
  by_cases hit : i∈keys
  · have busy : ¬test x (.le 16 11) := by simp [test,arm,hit,clear]
    rw [pick,if_pos hit]
    cases h : tag i with
    | none =>
      have yes : test x (.le 17 11) := by rw [test,old,h,clear];decide
      exact ⟨x,(Runs.no busy (Runs.yes yes (Runs.skip sc u x) _) _).mono (by decide),Sent.none ptr⟩
    | some d =>
      have p : x.index 17=d+1 := by rw [old,h];rfl
      have no : ¬test x (.le 17 11) := by rw [test,p,clear];omega
      obtain ⟨y,r,s⟩ := emit sc u hi ptr p
      exact ⟨y,(Runs.no busy (Runs.no no r _) _).mono (by decide),s⟩
  have yes : test x (.le 16 11) := by simp [test,arm,hit,clear]
  rw [pick,if_neg hit]
  exact ⟨x,(Runs.yes yes (Runs.skip sc u x) _).mono (by decide),Sent.none ptr⟩

#print axioms extend
#print axioms sendRun
end Donor
end PortArm
