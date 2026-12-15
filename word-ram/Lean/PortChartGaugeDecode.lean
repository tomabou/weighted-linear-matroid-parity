import PortChartGaugeTrimMasks

/-! A shared concrete decoder for the actual high control bank. No volatile caller address registers are required. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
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

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open Reroll (takeWord takeWordRun seek seekRun controlFloor)

structure Decoded (x : Ctrl F P) (Z J E B M T C L X Y V D S U : Nat) : Prop where
  start : x.index 26=J
  stop : x.index 18=E
  old : x.index 21=B
  mask : x.index 22=M
  rows : x.index 23=T
  cols : x.index 24=C
  boundary : x.index 25=L
  labels : x.index 19=X
  colLabels : x.index 14=Y
  endLabels : x.index 15=V
  signed : x.index 12=D
  cache : x.index 16=S
  queue : x.index 13=U
  pointer : x.index 35=Z+12

def load := takeWord 0 26 ;;ₚ takeWord 1 18 ;;ₚ takeWord 1 21 ;;ₚ takeWord 1 22 ;;ₚ takeWord 1 23 ;;ₚ takeWord 1 24 ;;ₚ takeWord 1 25 ;;ₚ takeWord 1 19 ;;ₚ takeWord 1 14 ;;ₚ takeWord 1 15 ;;ₚ takeWord 1 12 ;;ₚ takeWord 1 16 ;;ₚ takeWord 1 13
def decode (t : Table) := Reroll.seek t ;;ₚ load
def decodeFee (n : Nat) := Reroll.seekFee n+25

theorem held (h : Item x Z J E B M T C L X Y V D S U)
    (f : ∀i,Z≤i → i<Z+13 → y.index i=x.index i) :
    Item y Z J E B M T C L X Y V D S U :=
  ⟨(f _ (by omega) (by omega)).trans h.start,
    (f _ (by omega) (by omega)).trans h.stop,
    (f _ (by omega) (by omega)).trans h.old,
    (f _ (by omega) (by omega)).trans h.mask,
    (f _ (by omega) (by omega)).trans h.rows,
    (f _ (by omega) (by omega)).trans h.cols,
    (f _ (by omega) (by omega)).trans h.boundary,
    (f _ (by omega) (by omega)).trans h.labels,
    (f _ (by omega) (by omega)).trans h.colLabels,
    (f _ (by omega) (by omega)).trans h.endLabels,
    (f _ (by omega) (by omega)).trans h.signed,
    (f _ (by omega) (by omega)).trans h.cache,
    (f _ (by omega) (by omega)).trans h.queue⟩
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}


theorem unitRun (sc : Scalars P) (u : Input F P) (d i inc : Nat) (hd : 11≤d ∧ d<35)
    (c : x.index 35=Z+i) (lo : 49≤Z)
    (a : Item x Z J E B M T C L X Y V D S U) (h : x.index (Z+(i+inc))=k) :
    ∃ y,Runs sc u (takeWord inc d) x y (inc+1) ∧ Same x y ∧ y.index 35=Z+(i+inc) ∧
      Item y Z J E B M T C L X Y V D S U ∧
      y.index d=k ∧ ∀j,j≠35→j≠d→y.index j=x.index j := by
  obtain ⟨y,r,f,p,q,g⟩ := takeWordRun sc u d inc hd c (by omega)
  rw [Nat.add_assoc] at p q
  exact ⟨y,r,f,p,held a (fun _ l _=>f.same _ (by omega)),q.trans h,g⟩

theorem decodeRun (sc : Scalars P) (t : Table) (u : Input F P) (dim : x.index 1=physical u.n)
    (a : Item x (control t u.n) J E B M T C L X Y V D S U) :
    ∃ y,Runs sc u (decode t) x y (decodeFee u.n) ∧ Same x y ∧
      Decoded y (control t u.n) J E B M T C L X Y V D S U := by
  obtain ⟨m,p,f,cur,_⟩ := Reroll.seekRun sc t u dim
  have lo := controlFloor t u.n
  have same : Same x m := f
  have im := held a (y:=m) (fun _ h _=>f.same _ (by omega))
  obtain ⟨v0,p0,f0,c0,a0,d0,h0⟩ := unitRun sc u 26 0 0 (by decide) cur lo im im.start
  obtain ⟨v1,p1,f1,c1,a1,d1,h1⟩ := unitRun sc u 18 0 1 (by decide) c0 lo a0 a0.stop
  obtain ⟨v2,p2,f2,c2,a2,d2,h2⟩ := unitRun sc u 21 1 1 (by decide) c1 lo a1 a1.old
  obtain ⟨v3,p3,f3,c3,a3,d3,h3⟩ := unitRun sc u 22 2 1 (by decide) c2 lo a2 a2.mask
  obtain ⟨v4,p4,f4,c4,a4,d4,h4⟩ := unitRun sc u 23 3 1 (by decide) c3 lo a3 a3.rows
  obtain ⟨v5,p5,f5,c5,a5,d5,h5⟩ := unitRun sc u 24 4 1 (by decide) c4 lo a4 a4.cols
  obtain ⟨v6,p6,f6,c6,a6,d6,h6⟩ := unitRun sc u 25 5 1 (by decide) c5 lo a5 a5.boundary
  obtain ⟨v7,p7,f7,c7,a7,d7,h7⟩ := unitRun sc u 19 6 1 (by decide) c6 lo a6 a6.labels
  obtain ⟨v8,p8,f8,c8,a8,d8,h8⟩ := unitRun sc u 14 7 1 (by decide) c7 lo a7 a7.colLabels
  obtain ⟨v9,p9,f9,c9,a9,d9,h9⟩ := unitRun sc u 15 8 1 (by decide) c8 lo a8 a8.endLabels
  obtain ⟨v10,p10,f10,c10,a10,d10,h10⟩ := unitRun sc u 12 9 1 (by decide) c9 lo a9 a9.signed
  obtain ⟨v11,p11,f11,c11,a11,d11,h11⟩ := unitRun sc u 16 10 1 (by decide) c10 lo a10 a10.cache
  obtain ⟨v12,p12,f12,c12,a12,d12,h12⟩ := unitRun sc u 13 11 1 (by decide) c11 lo a11 a11.queue
  refine ⟨v12,p.seq (p0.seq (p1.seq (p2.seq (p3.seq (p4.seq (p5.seq (p6.seq (p7.seq (p8.seq (p9.seq (p10.seq (p11.seq (p12))))))))))))),same.link (f0.link (f1.link (f2.link (f3.link (f4.link (f5.link (f6.link (f7.link (f8.link (f9.link (f10.link (f11.link (f12))))))))))))),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,c12⟩
  · exact (h12 26 (by decide) (by decide)).trans ((h11 26 (by decide) (by decide)).trans ((h10 26 (by decide) (by decide)).trans ((h9 26 (by decide) (by decide)).trans ((h8 26 (by decide) (by decide)).trans ((h7 26 (by decide) (by decide)).trans ((h6 26 (by decide) (by decide)).trans ((h5 26 (by decide) (by decide)).trans ((h4 26 (by decide) (by decide)).trans ((h3 26 (by decide) (by decide)).trans ((h2 26 (by decide) (by decide)).trans ((h1 26 (by decide) (by decide)).trans (d0))))))))))))
  · exact (h12 18 (by decide) (by decide)).trans ((h11 18 (by decide) (by decide)).trans ((h10 18 (by decide) (by decide)).trans ((h9 18 (by decide) (by decide)).trans ((h8 18 (by decide) (by decide)).trans ((h7 18 (by decide) (by decide)).trans ((h6 18 (by decide) (by decide)).trans ((h5 18 (by decide) (by decide)).trans ((h4 18 (by decide) (by decide)).trans ((h3 18 (by decide) (by decide)).trans ((h2 18 (by decide) (by decide)).trans (d1)))))))))))
  · exact (h12 21 (by decide) (by decide)).trans ((h11 21 (by decide) (by decide)).trans ((h10 21 (by decide) (by decide)).trans ((h9 21 (by decide) (by decide)).trans ((h8 21 (by decide) (by decide)).trans ((h7 21 (by decide) (by decide)).trans ((h6 21 (by decide) (by decide)).trans ((h5 21 (by decide) (by decide)).trans ((h4 21 (by decide) (by decide)).trans ((h3 21 (by decide) (by decide)).trans (d2))))))))))
  · exact (h12 22 (by decide) (by decide)).trans ((h11 22 (by decide) (by decide)).trans ((h10 22 (by decide) (by decide)).trans ((h9 22 (by decide) (by decide)).trans ((h8 22 (by decide) (by decide)).trans ((h7 22 (by decide) (by decide)).trans ((h6 22 (by decide) (by decide)).trans ((h5 22 (by decide) (by decide)).trans ((h4 22 (by decide) (by decide)).trans (d3)))))))))
  · exact (h12 23 (by decide) (by decide)).trans ((h11 23 (by decide) (by decide)).trans ((h10 23 (by decide) (by decide)).trans ((h9 23 (by decide) (by decide)).trans ((h8 23 (by decide) (by decide)).trans ((h7 23 (by decide) (by decide)).trans ((h6 23 (by decide) (by decide)).trans ((h5 23 (by decide) (by decide)).trans (d4))))))))
  · exact (h12 24 (by decide) (by decide)).trans ((h11 24 (by decide) (by decide)).trans ((h10 24 (by decide) (by decide)).trans ((h9 24 (by decide) (by decide)).trans ((h8 24 (by decide) (by decide)).trans ((h7 24 (by decide) (by decide)).trans ((h6 24 (by decide) (by decide)).trans (d5)))))))
  · exact (h12 25 (by decide) (by decide)).trans ((h11 25 (by decide) (by decide)).trans ((h10 25 (by decide) (by decide)).trans ((h9 25 (by decide) (by decide)).trans ((h8 25 (by decide) (by decide)).trans ((h7 25 (by decide) (by decide)).trans (d6))))))
  · exact (h12 19 (by decide) (by decide)).trans ((h11 19 (by decide) (by decide)).trans ((h10 19 (by decide) (by decide)).trans ((h9 19 (by decide) (by decide)).trans ((h8 19 (by decide) (by decide)).trans (d7)))))
  · exact (h12 14 (by decide) (by decide)).trans ((h11 14 (by decide) (by decide)).trans ((h10 14 (by decide) (by decide)).trans ((h9 14 (by decide) (by decide)).trans (d8))))
  · exact (h12 15 (by decide) (by decide)).trans ((h11 15 (by decide) (by decide)).trans ((h10 15 (by decide) (by decide)).trans (d9)))
  · exact (h12 12 (by decide) (by decide)).trans ((h11 12 (by decide) (by decide)).trans (d10))
  · exact (h12 16 (by decide) (by decide)).trans (d11)
  · exact d12

#print axioms decodeRun
end Trim
end PortGauge
