import PortPackStamp
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}


variable {f f' : Nat→Bool} {path : Nat→Nat} {b : Alias}

open PortChart.Exit.Compact (ledger bud_eq tip_eq)
open PortChart.Exit.Reopen.Gauge.Device (rotate)

theorem carry (r : Backup.mounted x N w J D R ks)
    (high : ∀i,J≤i→i<D+2*ks.length→y.index i=x.index i)
    (mask : ∀i,R≤i→i<R+N*ks.length→y.index i=x.index i) (b₀ : J+7*ks.length≤D)
    (d₀ : D+2*ks.length≤R) (value : y.value=x.value) :
    Backup.mounted y N w J D R ks := by
  induction ks generalizing J D R with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at b₀ d₀ high mask
    rw [Nat.mul_succ] at mask
    have e:=r.1
    refine ⟨⟨(high _ (by omega) (by omega)).trans e.name,(high _ (by omega) (by omega)).trans e.top,
      (high _ (by omega) (by omega)).trans e.other,(high _ (by omega) (by omega)).trans e.side,?_,?_,
      (high _ (by omega) (by omega)).trans e.ptr,fun i hi=>(mask _ (by omega) (by omega)).trans (e.mark _ hi)⟩,
      ih r.2 (fun _ a b=>high _ (by omega) (by omega)) (fun _ a b=>mask _ (by omega) (by omega)) (by omega) (by omega)⟩
    · unfold Backup.linkAt
      rw [high _ (by omega) (by omega),high _ (by omega) (by omega),high _ (by omega) (by omega)]
      exact e.link
    simp only [Deck.value,value];exact e.fee
structure Dyed (x y : Ctrl F P) (M J R N n : Nat) : Prop extends Quiet x y where
  keep : ∀i,fence i→(i<M ∨ M+N≤i)→(i<J ∨ J+7*n≤i)→(i<R ∨ R+N*n≤i)→y.index i=x.index i
  pass : ∀j,j<n→y.index (J+7*j+1)=x.index (J+7*j+1)

theorem Dyed.extend (front : Once x y N U M T J D E n R w a b k)
    (site : Lanes N U M T J D R (n+1))
    (tail : Dyed y z M (J+7) (R+N) N n) :
    Dyed x z M J R N (n+1) := by
  obtain ⟨lo,s₀,s₁,s₂,s₃,s₄⟩:=site
  refine ⟨front.toQuiet.link tail.toQuiet,?_,?_⟩
  · intro i m e p q
    rw [Nat.mul_succ] at q
    exact (tail.keep _ m e (by omega) (by omega)).trans (front.same _ m e (by omega) (by omega))
  intro j hj
  cases j with
  | zero =>
    exact (tail.keep _ (.inr (by omega)) (by omega) (by omega) (by omega)).trans
      (front.same _ (.inr (by omega)) (by omega) (by omega) (by omega))
  | succ j =>
    rw [show J+7*(j+1)+1=J+7+7*j+1 by omega,tail.pass j (by omega)]
    exact front.same _ (.inr (by omega)) (by omega) (by omega) (by omega)

theorem Dyed.unshift (tail : Dyed y z M (J+7) (R+N) N n)
    (site : Lanes N U M T J D R (n+1)) (s : Seal y N J D R w a b k) :
    Seal z N J D R w a b k := by
  obtain ⟨lo,s₀,s₁,s₂,s₃,s₄⟩:=site
  refine s.move (fun _ m l=>tail.keep _ (.inr (by omega)) (by omega) (by omega) (by omega))
    (fun _ m l=>tail.keep _ (.inr (by omega)) (by omega) (by omega) (by omega))
    (fun _ m l=>tail.keep _ (.inr (by omega)) (by omega) (by omega) (by omega)) ?_
  simp only [Deck.value,tail.value]

theorem Once.keeper (front : Once x y N U M T J D E n R w a b k)
    (site : Lanes N U M T J D R (n+1)) (p : Keeper x N U M T a L) :
    Keeper y N U M T a L := by
  obtain ⟨lo,s₀,s₁,s₂,s₃,s₄⟩:=site
  exact ⟨fun _ hi=>(front.same _ (.inr (by omega)) (by omega) (by omega) (by omega)).trans
    (p.routed _ hi),fun _ hi=>(front.same _ (.inr (by omega)) (by omega) (by omega) (by omega)).trans
    (p.action _ hi),p.bound⟩

theorem Once.supply (front : Once x y N U M T J D E ks.length R w a b k)
    (site : Lanes N U M T J D R (ks.length+1))
    (data : Backup.mounted x N w (J+7) (D+2) (R+N) ks) :
    Backup.mounted y N w (J+7) (D+2) (R+N) ks := by
  obtain ⟨lo,s₀,s₁,s₂,s₃,s₄⟩:=site
  exact carry data
    (fun _ m l=>front.same _ (.inr (by omega)) (by omega) (by omega) (by omega))
    (fun _ m l=>front.same _ (.inr (by omega)) (by omega) (by omega) (by omega))
    (by omega) (by omega) front.value

#print axioms carry
#print axioms Dyed.extend
#print axioms Dyed.unshift
#print axioms Once.keeper
#print axioms Once.supply
end PortGauge.Trim.Pack
