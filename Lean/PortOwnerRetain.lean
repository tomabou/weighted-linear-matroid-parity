import PortOwnerReset

set_option linter.deprecated false
/-! The physical pop preserves the full old floor, the winner word and every cap data card while installing the new owner crown. Door readers consume the retired card before its reuse. -/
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


theorem retainFloor (v : Floor x N R V w) (a : Edit x y false N V w k)
    (h : Shell u g w) (top : Top w k) (lo : 49≤index R N) (gap : index R N+2≤V)
    (hi : ∀j∈w.cs,(w.link j).1<N) : Floor y N R V w:=by
  refine ⟨a.base v.toBase lo gap (hi _ top.1),?_⟩
  intro j m i r
  change Reveal _ _ _ (y.index (layer V N (w.link j).1+i))
  by_cases c:j=k
  · subst j
    rw [a.table i r]
    exact v.cells _ m _ r
  rw [a.earlier h top.1 m c (by omega) (hi _ m) r]
  exact v.cells _ m _ r

theorem releaseWithFloor (sc : Scalars P) (a : Ready t u R x s₀ r₀ w d ds f past)
    (cache : Cached x (physical u.n) R (vault u.n R) w)
    (shell : Shell u g w) (post : Shell u g₁ (forgetKey w k))
    (top : Top w k) (nd : w.cs.Nodup)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃y,Runs sc u (release t) x y (1328*physical u.n) ∧
      Posted t u R x y s₀ r₀ w (forgetKey w k) d ds f past ∧
      Floor y (physical u.n) R (vault u.n R) w ∧
      y.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k := by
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
  exact ⟨y,(q.seq r).mono (by omega),⟨stay,stay.ready a,
    c.pop u₀ shell post top nd (by unfold index;omega) (by unfold index;omega) a.bank.link⟩,
    retainFloor c.toFloor u₀ shell top (by unfold index;omega) (by unfold index;omega) a.bank.link,
    (stay.low a.bank.space _ (by unfold zeroCell;omega) (by unfold zeroCell index;omega)).trans ptr⟩

#print axioms retainFloor
#print axioms releaseWithFloor
end Machine

end PortOwnerView

