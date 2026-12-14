import PortOwnerReset
import PortOwnerCons
/-! After a birth, seek directly to the last of the four-word descriptors and push one and only one new layer. The cost does not depend on the length of the laminar chain. -/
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
open PortChart.Exit.Reopen (Shell)
variable {f past : Nat→Nat} {s₀ : FiveStore.Store F} {r₀ : PortRoster.Roster}
  {g g₁ : Shelf F} {xs : List Nat}

def seekLast := block [.mov 24 25,.dec 24,.dec 24,.dec 24,.dec 24]
def adjoin (t : Table) := (headerCmd t ;;ₚ seekLast) ;;ₚ pushOne

theorem adjoinRun (sc : Scalars P) (a : Ready t u R x s₀ r₀ v d ds f past)
    (cache : Cached x (physical u.n) R (vault u.n R) w)
    (shell : Shell u g w) (post : Shell u g₁ v) (ctx : Cons w v k) :
    ∃y,Runs sc u (adjoin t) x y (1329*physical u.n) ∧
      Posted t u R x y s₀ r₀ v v d ds f past := by
  have lo:=a.bank.space.nonzero
  have high:=a.bank.space.upper
  obtain ⟨z,q,e,p⟩:=headerRun sc a cache.toBase
  let m := after sc z [.mov 24 25,.dec 24,.dec 24,.dec 24,.dec 24]
  have d₀ : Runs sc u seekLast z m 5:=straight sc u z _
  have hold (i : Nat) (a : i≠24) : m.index i=z.index i := by
    unfold m
    simp only [after,act]
    repeat rw [set_ne _ _ a]
  have same : Untouched x m 10 48 :=
    ⟨fun i h=>(hold i (by omega)).trans (e.same i h),e.field,e.val,e.res⟩
  have lit : v.cs.length=w.cs.length+1:=by rw [ctx.order,List.length_cons]
  have pr : Progress x m R (vault u.n R) (physical u.n) w.cs.length v := by
    refine ⟨Relay.pure same _ _ _,?_,(hold _ (by decide)).trans p.dst,
      (hold _ (by decide)).trans p.tab,?_⟩
    · change z.index 25-1-1-1-1=_
      rw [p.dst,lit];unfold links;omega
    rw [prior,ctx.order,List.reverse_cons,List.take_left' List.length_reverse,List.reverse_reverse]
    exact moveStack ((cache.stack shell).cons ctx) same (by unfold index;omega) (by omega)
  obtain ⟨y,r,t₀⟩:=pr.step sc a post (by omega)
  have st:=t₀.stack
  rw [←lit,prior,←List.length_reverse (as:=v.cs),List.take_length,List.reverse_reverse] at st
  exact ⟨y,((q.seq d₀).seq r).mono (by omega),t₀.toRelay,t₀.ready a,st.done post⟩

#print axioms adjoinRun
end Machine

end PortOwnerView

