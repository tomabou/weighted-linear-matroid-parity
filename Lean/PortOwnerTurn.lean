import PortOwnerReverse
/-! Branch-conditioned walk readout. Reversal preserves the complete input stream, overwriting only its reserved opposite-orientation bank. -/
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

namespace Arm

open BoardWalk (Legs Route)
open PeelArray (Block)
variable {xs : Legs} {g z₀ : Nat}

def copyBack := (runUp 40 31 1 3 ;;ₚ block [.mov 41 40]) ;;ₚ walk
def reroute := copyBack ;;ₚ block [.mov 30 40,.mov 31 41,.mov 41 33,.mov 33 35,.mov 35 41]
def orient := block [.lit 39 0] ;;ₚ fork (.le 36 39) reroute (block [])

structure Stated (x : Ctrl F P) (S r g t₀ j : Nat) (xs : Legs) : Prop where
  left : x.index 30=S
  right : x.index 31=S+(data xs).length
  stem : x.index 32=r
  gate : x.index 33=g
  tip : x.index 34=t₀
  mate : x.index 35=j
  source : Block x.index S (data xs)

structure Moves (x y : Ctrl F P) (S N : Nat) : Prop where
  keep : ∀i,i<10 ∨ 42≤i → i<S+3*N ∨ S+5*N≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  same : y.index 36=x.index 36

theorem rerouteRun (sc : Scalars P) (u : Input F P) (a : Stated x S r g B j xs)
    (lo : 49≤S) (dim : x.index 1=N) (size : xs.length≤N) :
    ∃y,Runs sc u reroute x y (18*N+12) ∧ Moves x y S N ∧
      Stated y (S+3*N) r j B g (Route.flipped xs) := by
  obtain ⟨z,q,b⟩:=runUpRun sc u x 40 31 1 3 (by decide) (by unfold PortGauge.Trim.Yard.guard;decide)
    (by decide) (by decide)
  rw [dim] at q b
  let v:=setI z 41 (z.index 40)
  have e : Runs sc u (block [.mov 41 40]) z v 1:=straight sc u z _
  have hit (i : Nat) (hi : i≠11 ∧ i≠40 ∧ i≠41) : v.index i=x.index i :=
    (set_ne _ _ hi.2.2).trans (b.kept i hi.1 hi.2.1)
  have len:=length xs
  have last : z.index 40=S+3*N+(data xs).length := by rw [b.out,a.right];omega
  obtain ⟨m,w,p⟩:=walkRun sc u (a.source.copy (b:=v.index) (fun i l _=>hit i (by omega)))
    ((hit _ (by decide)).trans a.left) ((hit _ (by decide)).trans a.right)
    (show v.index 40=S+3*N+(data xs).length from last) lo (by omega)
  have held (i : Nat)
      (h : i≠11 ∧ i≠30 ∧ i≠37 ∧ i≠40 ∧ i≠41 ∧ (i<S+3*N ∨ S+5*N≤i)) : m.index i=x.index i :=
    (p.keep _ (by omega) (by omega) (by omega) (by omega)).trans (hit i (by omega))
  let y:=after sc m [.mov 30 40,.mov 31 41,.mov 41 33,.mov 33 35,.mov 35 41]
  have c : Runs sc u (block [.mov 30 40,.mov 31 41,.mov 41 33,.mov 33 35,.mov 35 41]) m y 5 :=
    straight sc u m _
  have hold (i : Nat) (e : i<10 ∨ 42≤i ∨ i=36) : y.index i=m.index i := by
    simp only [y,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have stop : m.index 41=S+3*N+(data xs).length :=
    (p.keep 41 (by decide) (by decide) (by decide) (by omega)).trans last
  refine ⟨y,(((q.seq e).seq w).seq c).mono (by omega),⟨?_,p.field.trans b.field,p.val.trans b.val,
    p.res.trans b.res,(hold _ (by decide)).trans (held _ (by omega))⟩,p.base,?_,?_,?_,?_,?_,?_⟩
  · intro i h v
    exact (hold i (by omega)).trans (held i (by omega))
  · change m.index 41=_
    rw [stop,flipped,List.length_reverse]
  · exact (held _ (by omega)).trans a.stem
  · exact (held _ (by omega)).trans a.mate
  · exact (held _ (by omega)).trans a.tip
  · exact (held _ (by omega)).trans a.gate
  rw [flipped]
  exact p.block.copy (fun i v _=>hold _ (by omega))

#print axioms rerouteRun
end Arm

end PortOwnerView

