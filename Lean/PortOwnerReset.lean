import PortOwnerWalk
/-! Full initialization is performed only at the start of an epoch. Thereafter winning releases read the actual zero-cell pointer and pop exactly one row in linear time. -/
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

open PortGauge.Trim.Yard.Files (links priceAt zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortChart.Exit.Reopen (Shell Top)
open PortChart.Exit.Station (forgetKey)
variable {f past : Nat→Nat} {s₀ : FiveStore.Store F} {r₀ : PortRoster.Roster}
  {g g₁ : Shelf F} {xs : List Nat}

def reset (t : Table) := (boot t ;;ₚ headerCmd t) ;;ₚ walk
def release (t : Table) := headerCmd t ;;ₚ carry false

structure Posted (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) (s₀ : FiveStore.Store F)
    (r₀ : PortRoster.Roster) (w v : Books P) (d : Desk F P) (ds : Nat→Option Nat) (f past : Nat→Nat) : Prop
    extends Relay x y R (vault u.n R) (physical u.n) where
  ready : Ready t u R y s₀ r₀ w d ds f past
  cached : Cached y (physical u.n) R (vault u.n R) v

theorem resetCost (h : 64≤N) (a : j≤N) :
    64*(N*N)+1300*N+(j*(28*N+5+2)+1)≤120*(N*N) := by
  have p:=Nat.mul_le_mul_left N h
  have q:=Nat.mul_le_mul_right (28*N+5+2) a
  simp only [Nat.mul_add,Nat.mul_comm N 64,Nat.mul_left_comm N 28] at p q ⊢
  omega

theorem resetRun (sc : Scalars P) (a : Ready t u R x s₀ r₀ w d ds f past)
    (shell : Shell u g w) :
    ∃y,Runs sc u (reset t) x y (120*(physical u.n*physical u.n)) ∧
      Posted t u R x y s₀ r₀ w w d ds f past := by
  have lo:=a.bank.space.nonzero
  have high:=a.bank.space.upper
  obtain ⟨r,p,f₀,l⟩:=bootRun sc a
  have fee:=f₀.relay (by omega)
  obtain ⟨z,q,e,k⟩:=headerRun sc (fee.ready a) l.toBase
  have init : Progress x z R (vault u.n R) (physical u.n) 0 w := by
    have v : Stack r (physical u.n) R (vault u.n R) w (prior w 0) := by
      refine ⟨l.toBase,l.door,l.bare,?_⟩
      intro ys j zs eq
      simp [prior] at eq
    exact ⟨fee.trans (Relay.pure e _ _ _),k.src,k.dst,k.tab,
      moveStack v e (by unfold index;omega) (by omega)⟩
  have c : ∃y,Runs sc u walk z y (w.cs.length*(28*physical u.n+5+2)+1) ∧
      Progress x y R (vault u.n R) (physical u.n) w.cs.length w := by
    refine iterate (fun j y=>Progress x y R (vault u.n R) (physical u.n) j w) init ?_ ?_
    · intro j lt y m
      exact ⟨by rw [test,m.dst,m.src];unfold links;omega,m.step sc a shell lt⟩
    intro y m
    rw [test,m.dst,m.src];exact Nat.le_refl _
  obtain ⟨y,u₀,m⟩:=c
  have v:=m.stack
  rw [prior,←List.length_reverse (as:=w.cs),List.take_length,List.reverse_reverse] at v
  exact ⟨y,((p.seq q).seq u₀).mono (resetCost lo a.bank.short),m.toRelay,m.ready a,v.done shell⟩

theorem releaseRun (sc : Scalars P) (a : Ready t u R x s₀ r₀ w d ds f past)
    (cache : Cached x (physical u.n) R (vault u.n R) w)
    (shell : Shell u g w) (post : Shell u g₁ (forgetKey w k))
    (top : Top w k) (nd : w.cs.Nodup)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃y,Runs sc u (release t) x y (1328*physical u.n) ∧
      Posted t u R x y s₀ r₀ w (forgetKey w k) d ds f past := by
  have lo:=a.bank.space.nonzero
  have high:=a.bank.space.upper
  obtain ⟨z,q,e,p⟩:=headerRun sc a cache.toBase
  have b:=Relay.pure e R (vault u.n R) (physical u.n)
  have c : Cached z (physical u.n) R (vault u.n R) w :=
    cache.keep (by omega) a.bank.link (fun _ h=>e.same _ (by unfold Fence index at h;omega))
  have addr : z.index 27=priceAt (vault u.n R) f k := by
    rw [p.win,e.same _ (by unfold zeroCell;omega),ptr]
  obtain ⟨y,r,u₀⟩:=carryRun sc u false (b.ready a).bank.toHome top.1 (a.bank.link _ top.1) addr
    p.tab (b.ready a).plan.size c.toBase lo (by omega)
  have stay := b.trans (editRelay u₀ (by omega) (a.bank.link _ top.1) R)
  exact ⟨y,(q.seq r).mono (by omega),stay,stay.ready a,
    c.pop u₀ shell post top nd (by unfold index;omega) (by unfold index;omega) a.bank.link⟩

#print axioms resetRun
#print axioms releaseRun
end Machine

end PortOwnerView

