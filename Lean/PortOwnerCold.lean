import PortOwnerBirth
/-! Validated fresh inventory on the existing live chart. Neither the current card order nor the old directory is overwritten. Width cost is quadratic once per epoch, never charged at a tick. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Machine

open PortGauge.Trim.Yard.Files.Repair (Ready)
variable {r₀ : PortRoster.Roster} {s₀ : FiveStore.Store F} {f past : Nat→Nat}

def boot (t : Table) := ((setup t ;;ₚ launch) ;;ₚ pin) ;;ₚ write

structure Cold (x : Ctrl F P) (R V N : Nat) : Prop extends Base x N R V where
  door : x.index (index R N+1)=V+8*(N*N)
  bare : ∀i<N,x.index (crowns V N+i)=0

theorem Cold.blank (c : Cold x R V N) (z : w.cs=[]) : Cached x N R V w := by
  refine ⟨⟨c.toBase,?_⟩,c.door,?_⟩
  · intro k m
    rw [z] at m
    contradiction
  intro i h
  rw [Exit.Reopen.headKey,z]
  exact c.bare i h

theorem bootPrice (h : 64≤N) :
    900*N+(N*(30*N+7+2)+1)+(4*N+8)+(N*(4*N+7+2)+1)≤64*(N*N) := by
  have p:=Nat.mul_le_mul_left N h
  simp only [Nat.mul_add,Nat.mul_left_comm N 30,Nat.mul_left_comm N 4] at *
  omega

theorem bootRun (sc : Scalars P) (a : Ready t u R x s₀ r₀ w d ds f past) :
    ∃y,Runs sc u (boot t) x y (64*(physical u.n*physical u.n)) ∧
      Span x y R (vault u.n R) (physical u.n) ∧ Cold y R (vault u.n R) (physical u.n) := by
  have lo:=a.bank.space.nonzero
  have high:=a.bank.space.upper
  obtain ⟨m,p,f₀,b⟩:=setupRun sc a.plan.space a.plan.arena a.reg a.plan.size lo
  obtain ⟨z,p₁,q⟩:=launchRun sc u b
  have l : 49≤index R (physical u.n):=by unfold index;omega
  have hi : index R (physical u.n)+2≤atlas (vault u.n R) (physical u.n):=
    by unfold index atlas;omega
  obtain ⟨v,p₂,c,r⟩:=pinRun sc u b q l
  have s : Span x v R (vault u.n R) (physical u.n):=
    ⟨fun i e=>(c.keep _ e).trans (f₀.same i e.1),c.field.trans f₀.field,c.val.trans f₀.val,
      c.res.trans f₀.res⟩
  obtain ⟨y,p₃,g⟩:=writeRun sc u s r l hi
  exact ⟨y,(((p.seq p₁).seq p₂).seq p₃).mono (bootPrice lo),g.toSpan,
    ⟨⟨g.square,g.slot⟩,g.door,g.code⟩⟩

#print axioms bootRun
#print axioms Cold.blank
end Machine

end PortOwnerView

