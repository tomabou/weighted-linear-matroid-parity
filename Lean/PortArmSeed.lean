import PortArmBlank
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Raw initial owner bank. No supplied table, high address, or pair
names: all words recovered from N and the reserved arena header. -/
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

open ForestLine.Executable (Book Desk Cutout)
open Stack (Keep)
open Donor (bank Tagged)
namespace Seed
variable {s : Book P} {M : Nat}


def prepare := block [.mov 27 12,.mov 19 12,.lit 15 0] ;;ₚ hop 19 1 2
def owners := block [.mov 19 27,.mov 20 27] ;;ₚ hop 19 1 2 ;;ₚ hop 20 1 8 ;;ₚ
  block [.lit 15 0,.lit 11 0]
def seed := prepare ;;ₚ pairs ;;ₚ owners ;;ₚ rows
def program (t : Table) := address t ;;ₚ seed

structure Blank (s : Book P) (tag : Nat→Option Nat) : Prop where
  block : ∀ i,s.g.block i=i/2
  prev : ∀ k,s.prev k=none
  gate : ∀ k,s.gate k=0
  donor : ∀ k,tag k=none

variable {tag : Nat→Option Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem prepareRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=N) (base : x.index 12=T) :
    ∃ y,Runs sc u prepare x y (5*N+5) ∧ Untouched x y 10 27 ∧
      y.index 27=T ∧ Reg T N 0 0 y := by
  let z := after sc x [.mov 27 12,.mov 19 12,.lit 15 0]
  have p : Runs sc u (block [.mov 27 12,.mov 19 12,.lit 15 0]) x z 3 := straight sc u _ _
  have e := hopRun sc u z 19 1 2 (by decide) (by decide) (by decide)
  rw [show z.index 1=N by simp [z,after,act,setI,put,dim]] at e
  let y := jumped z 19 2 N
  refine ⟨y,(p.seq e).mono (by omega),⟨?_,rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩
  · intro i h;simp only [y,z,jumped,after,act];repeat rw [set_ne _ _ (by omega)]
  all_goals simp [y,z,jumped,after,act,base,dim,setI,put,owner,slot,Nat.mul_comm]

theorem ownersRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=N) (base : x.index 27=T) :
    ∃ y,Runs sc u owners x y (16*N+8) ∧ Untouched x y 10 20 ∧ Lane T N 0 y := by
  let z := after sc x [.mov 19 27,.mov 20 27]
  have p : Runs sc u (block [.mov 19 27,.mov 20 27]) x z 2 := straight sc u _ _
  have e := hopRun sc u z 19 1 2 (by decide) (by decide) (by decide)
  rw [show z.index 1=N by simp [z,after,act,setI,put,dim]] at e
  let v := jumped z 19 2 N
  have f := hopRun sc u v 20 1 8 (by decide) (by decide) (by decide)
  rw [show v.index 1=N by simp [v,z,jumped,after,act,setI,put,dim]] at f
  let y := after sc (jumped v 20 8 N) [.lit 15 0,.lit 11 0]
  have q : Runs sc u (block [.lit 15 0,.lit 11 0]) (jumped v 20 8 N) y 2 := straight sc u _ _
  refine ⟨y,(p.seq (e.seq (f.seq q))).mono (by omega),⟨?_,rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩
  · intro i h;simp only [y,v,z,jumped,after,act];repeat rw [set_ne _ _ (by omega)]
  all_goals simp [y,v,z,jumped,after,act,base,dim,setI,put,owner,bank,Nat.mul_comm]

theorem seedRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (dim : x.index 1=N) (even : N%2=0) (base : x.index 12=T)
    (a : Blank s tag) :
    ∃ y,Runs sc u seed x y (42*N+15) ∧ Keep x y 10 27 T (T+9*N) ∧
      Directory T N y s ∧ Tagged T N y tag := by
  obtain ⟨v,e,m,ori,start⟩ := prepareRun sc u dim base
  obtain ⟨b,p,n,o⟩ := pairsRun sc u low even start
  have ori' := (n.same 27 (by decide) (by omega)).trans ori
  have dim' := (n.same 1 (by decide) (by omega)).trans start.dim
  obtain ⟨q,f,r,ready⟩ := ownersRun sc u dim' ori'
  obtain ⟨y,g,l⟩ := rowsRun sc u low ready
  have left : Keep x v 10 27 T (T+9*N) := Keep.small m (by decide) (by decide) _ _
  have next : Keep b q 10 27 T (T+9*N) := Keep.small r (by decide) (by decide) _ _
  have all := (((left.trans (n.span (by decide) (by decide) (by omega) (by unfold slot;omega))).trans
     next).trans (l.frame.span (by decide) (by decide) (by unfold slot;omega) (by omega)))
  refine ⟨y,(e.seq (p.seq (f.seq g))).mono (by omega),all,
    ⟨⟨?_,?_,?_⟩,⟨?_,?_,l.name⟩⟩,?_⟩
  · intro i h;rw [a.block];exact o.bounded _ h
  · intro i h;rw [a.block]
    exact (l.frame.same _ (by unfold slot;omega) (by unfold slot;omega)).trans
      ((r.same _ (by unfold slot;omega)).trans (o.addr _ h))
  · intro i h
    exact (l.frame.same _ (by unfold slot;omega) (by unfold slot;omega)).trans
      ((r.same _ (by unfold slot;omega)).trans (o.name _ h))
  · intro k h;rw [a.prev,pointer];exact l.prev _ h
  · intro k h;rw [a.gate];exact l.gate _ h
  intro k h;rw [a.donor];exact l.tag _ h

theorem programRun (sc : Scalars P) (h : PortFreshBank.Space tab u x)
    (ar : Arena tab u R x) (d : x.index 1=physical u.n)
    (a : Blank s tag) :
    ∃ y,Runs sc u (program tab) x y (466*physical u.n+81) ∧
      Keep x y 10 27 (mark u.n R) (mark u.n R+9*physical u.n) ∧
      Directory (mark u.n R) (physical u.n) y s ∧ Tagged (mark u.n R) (physical u.n) y tag := by
  obtain ⟨v,e,m,ptr⟩ := addressRun sc h ar d
  have lo : 36<mark u.n R := by have := (room ar).2.1;unfold mark;omega
  obtain ⟨y,p,l,dir,tags⟩ := seedRun sc u lo ptr.dim (by unfold physical;omega) ptr.ptr a
  exact ⟨y,(e.seq p).mono (by omega),
    ⟨fun _ h b=>(l.same _ h b).trans (m.keep _ (by omega)),l.field.trans m.field,
      l.val.trans m.val,l.res.trans m.res⟩,dir,tags⟩

#print axioms programRun
end Seed
end PortArm
