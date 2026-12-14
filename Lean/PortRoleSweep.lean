import PortRoleSteer

/-! A single physical pass; labels not used by the mathematical
panel are safe too, because every slot points into the directory. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched hop jumped hopRun)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortClockShift (code)
open PortScanArena (Arena Protected)
open PortFreshBank (Space)
open StencilPort (header)
open ParityGuard (Role)
open ForestLine.Executable (Book Desk Frontline)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {N T n R i j k b l p q : Nat} {s : Book P} {a : Desk F P} {f : Frontline F P}
open PortArm (owner slot)
variable {B : Nat}

def beginSweep : List Atom := [.lit 10 0,.lit 11 0,.lit 12 1]
def sweep := block beginSweep ;;ₚ loop (.le 1 10) handle

structure SetUp (T B N : Nat) (x : Ctrl F P) : Prop where
  low : 128≤T
  fit : T+6*N≤B
  src : x.index 35=T
  dst : x.index 36=B
  dim : x.index 1=N
  valid : ∀ i,i<N→ T≤x.index (slot T i) ∧ x.index (slot T i)+2<B

structure Pass (T B k : Nat) (x y : Ctrl F P) : Prop where
  written : ∀ i,i<k → y.index (B+i)=computed x T B i
  keep : ∀ i, i<10 ∨ 18<i → i≠35 → i≠36 → i<B ∨ B+k≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  src : y.index 35=slot T k
  dst : y.index 36=B+k
  cursor : y.index 10=k
  zero : y.index 11=0
  one : y.index 12=1

theorem Pass.same (s : SetUp T B N x) (h : Pass T B k x y)
    (uk : k<N) : color y=computed x T B k := by
  have f := s.fit
  have l := s.low
  have e := s.valid k uk
  have low : T≤slot T k := by unfold slot;omega
  have high : slot T k<B := by unfold slot;omega
  have rl (i : Nat) (a : 18<i) (b : i≠35) (c : i≠36) (d : i<B) :
      y.index i=x.index i := h.keep _ (.inr a) b c (.inl d)
  simp only [color,computed,h.src,h.dst,h.cursor]
  rw [h.keep (B+k) (by omega) (by omega) (by omega) (by omega),
    rl (slot T k) (by omega) (by omega) (by omega) high]
  repeat rw [rl _ (by omega) (by omega) (by omega) (by omega)]

theorem Pass.next (s : SetUp T B N x) (h : Pass T B k x y)
    (uk : k<N) (m : Touched y z) : Pass T B (k+1) x z := by
  have d := h.dst
  have l := s.low
  have f := s.fit
  refine ⟨?_,?_,m.val.trans h.val,m.field.trans h.field,m.res.trans h.res,
    ?_,?_,by rw [m.step,h.cursor],?_,?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact (m.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (h.written i lt)
    rw [←d,m.atDest,h.same s uk]
  · intro i lo a b out
    exact (m.keep _ (by omega) (by omega) a b (by omega)).trans
      (h.keep _ lo a b (by omega))
  · rw [m.src,h.src]
    unfold slot;omega
  · rw [m.dst,d,Nat.add_assoc]
  · exact (m.keep _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans h.zero
  exact (m.keep _ (by decide) (by decide) (by decide) (by decide) (by omega)).trans h.one

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem Pass.more (sc : Scalars P) (u : Input F P) (s : SetUp T B N x) (h : Pass T B k x y)
    (uk : k<N) :
    ¬test y (.le 1 10) ∧ ∃ z, Runs sc u handle y z 37 ∧ Pass T B (k+1) x z := by
  have l := s.low
  have f := s.fit
  have ok : 128≤y.index (y.index 35) := by
    rw [h.src,h.keep _ (by unfold slot;omega) (by unfold slot;omega)
      (by unfold slot;omega) (by unfold slot;omega)]
    exact Nat.le_trans l (s.valid k uk).1
  obtain ⟨z,r,m⟩ := handleRun sc u ok (by rw [h.dst];omega) h.zero h.one
  refine ⟨?_,z,r,h.next s uk m⟩
  rw [test,h.cursor,h.keep _ (by decide) (by decide) (by decide) (by omega),s.dim]
  omega

theorem sweepRun (sc : Scalars P) (u : Input F P) (s : SetUp T B N x) :
    ∃ y, Runs sc u sweep x y (39*N+4) ∧ Pass T B N x y := by
  have f := s.fit
  have l := s.low
  have base : Pass T B 0 x (after sc x beginSweep) := by
    refine ⟨fun _ hi=>by omega,?_,rfl,rfl,rfl,s.src,s.dst,rfl,rfl,rfl⟩
    intro i lo _ _ _
    simp only [beginSweep,after,act]
    repeat rw [set_ne _ _ (by omega)]
  obtain ⟨y,g,m⟩ := iterate (sc:=sc) (u:=u) (n:=N) (d:=.le 1 10)
    (body:=handle) (k:=37) (fun i y=>Pass T B i x y) base
    (fun _ a _ h=>h.more sc u s a) (fun _ h=>by
      rw [test,h.cursor,h.keep _ (by decide) (by decide) (by decide) (by omega),s.dim];omega)
  exact ⟨y,((straight sc u x beginSweep).seq g).mono (by change 3+_≤_;omega),m⟩

#print axioms Pass.same
#print axioms Pass.next
#print axioms Pass.more
#print axioms sweepRun

end PortRole
