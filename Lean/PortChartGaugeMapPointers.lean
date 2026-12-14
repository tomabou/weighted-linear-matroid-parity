import PortChartGaugeMapRead

/-! Reading the route map and raw axis pointer words with measured address arithmetic. The prior replay may destroy every low scratch word except the common Stencil ABI. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Reroll
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open PortSlotBijection (swap)
open StencilPivotQueue (Pairs words)
open Form (Patch Raw)
variable {us : Pairs} {Y Z : Nat}

theorem Pointers.move (a : Pointers x Z T X Y V) (h : Same x y)
    (lo : 49≤Z) : Pointers y Z T X Y V :=
  ⟨(h.same _ (by omega)).trans a.maps,(h.same _ (by omega)).trans a.labels,
    (h.same _ (by omega)).trans a.middle,(h.same _ (by omega)).trans a.last⟩
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem takeWordRun (sc : Scalars P) (u : Input F P) (d inc : Nat) (hd : 11≤d ∧ d<35)
    (p : x.index 35=Z) (lo : 49≤Z) :
    ∃ y,Runs sc u (takeWord inc d) x y (inc+1) ∧ Same x y ∧ y.index 35=Z+inc ∧
      y.index d=x.index (Z+inc) ∧ ∀i,i≠35 → i≠d → y.index i=x.index i := by
  let m := setI x 35 (x.index 35+inc)
  let y := setI m d (m.index (m.index 35))
  have g : Runs sc u (block [.get d 35]) m y 1 := straight sc u m _
  have keep (i : Nat) (a : i≠35) (b : i≠d) : y.index i=x.index i := by
    unfold y m;rw [set_ne _ _ b,set_ne _ _ a]
  refine ⟨y,(Replay.manyRun _ _ _ _ _).seq g,
    ⟨fun _ h=>keep _ (by omega) (by omega),rfl,rfl,rfl⟩,?_,?_,keep⟩
  · unfold y m;rw [set_ne _ _ (by omega),set_eq,p]
  unfold y m;rw [set_eq,set_eq,p,set_ne _ _ (by omega)]

theorem locateRead (sc : Scalars P) (u : Input F P)
    (a : Pointers x Z T X Y V) (cur : x.index 35=Z) (lo : 49≤Z) :
    ∃ y,Runs sc u locateOps x y 14 ∧ Same x y ∧
      y.index 24=T ∧ y.index 25=T ∧ y.index 14=X ∧ y.index 15=Y ∧ y.index 16=V ∧
      y.index 12=x.index 12 ∧ y.index 13=x.index 13 := by
  obtain ⟨v0,p0,f0,c0,d0,h0⟩ := takeWordRun sc u 24 4 (by decide) cur (by omega)
  obtain ⟨v1,p1,f1,c1,d1,h1⟩ := takeWordRun sc u 25 0 (by decide) c0 (by omega)
  obtain ⟨v2,p2,f2,c2,d2,h2⟩ := takeWordRun sc u 14 3 (by decide) c1 (by omega)
  obtain ⟨v3,p3,f3,c3,d3,h3⟩ := takeWordRun sc u 15 1 (by decide) c2 (by omega)
  obtain ⟨v4,p4,f4,_,d4,h4⟩ := takeWordRun sc u 16 1 (by decide) c3 (by omega)
  have all := f0.link (f1.link (f2.link (f3.link f4)))
  refine ⟨v4,p0.seq (p1.seq (p2.seq (p3.seq p4))),all,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h4 24 (by decide) (by decide),h3 24 (by decide) (by decide),h2 24 (by decide) (by decide),h1 24 (by decide) (by decide),d0]
    exact a.maps
  · rw [h4 25 (by decide) (by decide),h3 25 (by decide) (by decide),h2 25 (by decide) (by decide),d1]
    rw [f0.same _ (by omega)]
    exact a.maps
  · rw [h4 14 (by decide) (by decide),h3 14 (by decide) (by decide),d2]
    rw [f1.same _ (by omega)]
    rw [f0.same _ (by omega)]
    exact a.labels
  · rw [h4 15 (by decide) (by decide),d3]
    rw [f2.same _ (by omega)]
    rw [f1.same _ (by omega)]
    rw [f0.same _ (by omega)]
    exact a.middle
  · rw [d4]
    rw [f3.same _ (by omega)]
    rw [f2.same _ (by omega)]
    rw [f1.same _ (by omega)]
    rw [f0.same _ (by omega)]
    exact a.last
  · rw [h4 12 (by decide) (by decide),h3 12 (by decide) (by decide),h2 12 (by decide) (by decide),h1 12 (by decide) (by decide),h0 12 (by decide) (by decide)]
  rw [h4 13 (by decide) (by decide),h3 13 (by decide) (by decide),h2 13 (by decide) (by decide),h1 13 (by decide) (by decide),h0 13 (by decide) (by decide)]

theorem locateRun (sc : Scalars P) (u : Input F P)
    (a : Pointers x (control t u.n) T X Y V) (size : x.index 1=physical u.n) :
    ∃ y,Runs sc u (locate t) x y (physical u.n*51+19) ∧ Same x y ∧
      y.index 24=T ∧ y.index 25=T+physical u.n ∧ y.index 14=X ∧ y.index 15=Y ∧ y.index 16=V ∧
      y.index 12=x.index 12 ∧ y.index 13=x.index 13 := by
  obtain ⟨m,p,f,c,l⟩ := seekRun sc t u size
  have low := controlFloor t u.n
  obtain ⟨n,q,g,d,e,i,j,k,u₁,u₂⟩ := locateRead sc u (a.move f low) c low
  have dim : n.index 1=physical u.n := ((Same.link f g).same 1 (by decide)).trans size
  let y := jumped n 25 1 (n.index 1)
  have r : Runs sc u (hop 25 1 1) n y (n.index 1*4+2) :=
    hopRun sc u n _ _ _ (by decide) (by decide) (by decide)
  have hold (i : Nat) (m : i≠25) (a : i≠11) : y.index i=n.index i := by
    unfold y jumped;rw [set_ne _ _ a,set_ne _ _ m]
  have h : Same n y := ⟨fun _ h=>hold _ (by omega) (by omega),rfl,rfl,rfl⟩
  exact ⟨y,(p.seq (q.seq r)).mono (by rw [dim,seekFee];omega),Same.link f (g.link h),
    (hold _ (by decide) (by decide)).trans d,
    by unfold y jumped;rw [set_ne _ _ (by decide),set_eq,Nat.mul_one,e,dim],
    (hold _ (by decide) (by decide)).trans i,(hold _ (by decide) (by decide)).trans j,
    (hold _ (by decide) (by decide)).trans k,
    (hold _ (by decide) (by decide)).trans (u₁.trans (l _ (by decide) (by decide))),
    (hold _ (by decide) (by decide)).trans (u₂.trans (l _ (by decide) (by decide)))⟩

#print axioms locateRun
end Reroll
end PortGauge

