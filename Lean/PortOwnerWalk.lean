import PortOwnerHeader
/-! The bottom-up card loop consumes one stored price pointer per iteration. The ordered stack invariant is recovered from the actual registered file order. -/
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
  {g : Shelf F} {xs : List Nat}

def prior (w : Books P) (j : Nat) := (w.cs.reverse.take j).reverse

theorem prior.sub (w : Books P) (j : Nat) : prior w j⊆w.cs :=
  fun _ m=>List.mem_reverse.mp (List.take_subset _ _ (List.mem_reverse.mp m))

theorem prior.fresh (nd : w.cs.reverse.Nodup) (p : j<w.cs.reverse.length) :
    w.cs.reverse[j]∉prior w j := by
  have n:=nd.sublist (List.take_sublist (j+1) _)
  rw [List.take_succ_eq_append_getElem p] at n
  intro v
  exact (List.nodup_append.mp n).2.2 _ (List.mem_reverse.mp v) _ List.mem_cons_self rfl

theorem moveStack (a : Stack x N R V w xs) (g : Untouched x y 10 48)
    (lo : 49≤index R N) (high : 49≤V) : Stack y N R V w xs := by
  refine ⟨moveBase a.toBase lo high g,(g.same _ (by omega)).trans a.door,
    fun _ hi=>(g.same _ (by unfold crowns atlas;omega)).trans (a.tips _ hi),?_⟩
  intro ys k zs e i m
  exact (g.same _ (by unfold layer;omega)).trans (a.rowsAt _ _ _ e i m)

def next := block [.get 27 24,.inc 24,.inc 24,.inc 24,.inc 24]
def pushOne := next ;;ₚ carry true
def walk := loop (.le 25 24) pushOne

structure Progress (x y : Ctrl F P) (R V N j : Nat) (w : Books P) : Prop
    extends Relay x y R V N where
  src : y.index 24=links V N j
  dst : y.index 25=links V N w.cs.length
  tab : y.index 26=atlas V N
  stack : Stack y N R V w (prior w j)

theorem Progress.step (sc : Scalars P) (a : Ready t u R x s₀ r₀ w d ds f past)
    (shell : Shell u g w) (p : Progress x y R (vault u.n R) (physical u.n) j w)
    (lt : j<w.cs.length) :
    ∃z,Runs sc u pushOne y z (28*physical u.n+5) ∧
        Progress x z R (vault u.n R) (physical u.n) (j+1) w := by
  have h:=p.ready a
  have lo:=h.bank.space.nonzero
  have hi:=h.bank.space.upper
  have l : 49≤index R (physical u.n):=by unfold index;omega
  have gt : index R (physical u.n)+2≤vault u.n R:=by unfold index;omega
  have m : j<w.cs.reverse.length:=by rw [List.length_reverse];exact lt
  have k : w.cs.reverse[j]∈w.cs:=List.mem_reverse.mp (List.getElem_mem m)
  let r:=after sc y [.get 27 24,.inc 24,.inc 24,.inc 24,.inc 24]
  have b : Runs sc u next y r 5:=straight sc u y _
  have hold (i : Nat) (v : i≠24 ∧ i≠27) : r.index i=y.index i := by
    simp only [r,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have eq : Untouched y r 10 48 := ⟨fun _ v=>hold _ (by omega),rfl,rfl,rfl⟩
  have file:= (Relay.pure eq R (vault u.n R) (physical u.n)).ready h
  have st:=moveStack p.stack eq l (by omega)
  have addr : r.index 27=priceAt (vault u.n R) f w.cs.reverse[j] := by
    change y.index (y.index 24)=_
    rw [p.src]
    exact (h.bank.address _ m).price
  obtain ⟨z,c,e⟩:=carryRun sc u true file.bank.toHome k (h.bank.link _ k) addr
    ((hold _ (by decide)).trans p.tab) file.plan.size st.toBase lo (by omega)
  have fixed (i : Nat) (v : 24≤i ∧ i≤26) : z.index i=r.index i :=
    e.keep _ (by unfold core;omega) (by unfold layer;omega) (by unfold crowns atlas;omega)
  refine ⟨z,(b.seq c).mono (by omega),(p.toRelay.trans (Relay.pure eq _ _ _)).trans
    (editRelay e (by omega) (h.bank.link _ k) _),?_,
    (fixed _ (by decide)).trans ((hold _ (by decide)).trans p.dst),
    (fixed _ (by decide)).trans ((hold _ (by decide)).trans p.tab),?_⟩
  · rw [fixed _ (by decide)]
    change y.index 24+1+1+1+1=_
    rw [p.src]
    unfold links
    omega
  rw [prior,List.take_succ_eq_append_getElem m,List.reverse_append]
  exact st.push e shell k (prior.sub _ _) (prior.fresh h.bank.distinct m) l gt h.bank.link

#print axioms Progress.step
end Machine

end PortOwnerView

