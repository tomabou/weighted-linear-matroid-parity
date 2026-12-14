import PortArmDonors
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The leader receives the actual fresh bud only in the normal case.
All other armed blocks lose their old tags; inactive tags are untouched.
All label and stream cursors are advanced by literal increments. -/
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

structure Ptr (T N k i : Nat) (seat : Option Nat) (x : Ctrl F P) : Prop where
  visitor : x.index 12=owner T N i
  label : x.index 13=bank T N+i
  tick : x.index 15=i
  size : x.index 1=N
  zero : x.index 11=0
  code : x.index 19=encode seat
  leader : x.index 26=owner T N k
  target : x.index 20=head T N

theorem Ptr.move (h : Ptr T N k i seat x) (e : ∀ j,j<37→j≠14→j≠16→j≠17→y.index j=x.index j) :
    Ptr T N k i seat y := by
  cases h
  constructor <;> rw [e _ (by decide) (by decide) (by decide) (by decide)] <;> assumption

structure Replaced (x y : Ctrl F P) (A a : Nat) : Prop where
  eq : y.index A=a
  keep : ∀ j,j≠A→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def update := equal 12 26 (block [.save 13 19]) (fork (.le 16 11) skip (block [.save 13 11]))
def advance : List Atom := [.inc 12,.inc 12,.inc 12,.inc 12,.inc 13,.inc 15]
def reads : List Atom := [.get 16 12,.get 17 13]
def body := block reads ;;ₚ send ;;ₚ update ;;ₚ block advance
def program := loop (.le 1 15) body

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem saved (sc : Scalars P) (u : Input F P) (r : Nat)
    (ptr : x.index 13=A) (val : x.index r=a) :
    ∃ y, Runs sc u (block [.save 13 r]) x y 1 ∧ Replaced x y A a := by
  let y := setI x A a
  have q : act sc x (.save 13 r)=y := by rw [act,ptr,val]
  have r := straight sc u x [.save 13 r]
  rw [after,q] at r
  exact ⟨y,r,set_eq _ _ _,fun _ h=>set_ne _ _ h,rfl,rfl,rfl⟩

theorem updateRun (sc : Scalars P) (u : Input F P)
    (p : Ptr T N k i seat x) (m : x.index (bank T N+i)=encode (tag i))
    (arm : x.index 16=(decide (i∈keys)).toNat) :
    ∃ y, Runs sc u update x y 6 ∧ Replaced x y (bank T N+i) (encode (next tag keys k seat i)) := by
  by_cases eq : i=k
  · obtain ⟨y,r,h⟩ := saved sc u _ p.label p.code
    rw [next,if_pos eq]
    exact ⟨y,(Runs.eq (by rw [p.visitor,p.leader,eq]) r _).mono (by decide),h⟩
  have ne : x.index 12≠x.index 26 := by rw [p.visitor,p.leader];unfold owner;omega
  rw [next,if_neg eq]
  by_cases hit : i∈keys
  · have busy : ¬test x (.le 16 11) := by simp [test,arm,hit,p.zero]
    obtain ⟨y,r,h⟩ := saved sc u _ p.label p.zero
    rw [if_pos hit]
    exact ⟨y,(Runs.ne ne (Runs.no busy r _) _).mono (by decide),h⟩
  rw [if_neg hit]
  have yes : test x (.le 16 11) := by simp [test,arm,hit,p.zero]
  exact ⟨x,(Runs.ne ne (Runs.yes yes (Runs.skip sc u x) _) _).mono (by decide),
    ⟨m,fun _ _=>rfl,rfl,rfl,rfl⟩⟩

theorem bump (sc : Scalars P) (u : Input F P) (p : Ptr T N k i seat x) :
    ∃ y,Runs sc u (block advance) x y 6 ∧ Ptr T N k (i+1) seat y ∧
      Untouched x y 12 15 ∧ y.index 14=x.index 14 := by
  let y := after sc x advance
  refine ⟨y,straight sc u x advance,⟨?_,?_,?_,p.size,p.zero,p.code,p.leader,p.target⟩,
    ⟨?_,rfl,rfl,rfl⟩,rfl⟩
  · change x.index 12+1+1+1+1=_
    rw [p.visitor];unfold owner;omega
  · change x.index 13+1=_
    rw [p.label,Nat.add_assoc]
  · exact congrArg Nat.succ p.tick
  intro j h
  simp [y,advance,after,act,setI,put,show j≠12 by omega,show j≠13 by omega,show j≠15 by omega]

#print axioms updateRun
#print axioms bump
end Donor
end PortArm
