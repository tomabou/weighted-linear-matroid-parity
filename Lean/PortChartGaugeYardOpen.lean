import PortChartGaugeYardSeed

/-! Pointer initialization for the two-pass archive writer. No chart, penalty metadata, or old mask storage is changed. -/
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

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}

def lengths := runUp 20 28 22 1 ;;ₚ runUp 21 24 1 1
def resetOps : List Atom := [.mov 23 25,.lit 30 0,.mov 36 86,.mov 38 27]
def prime (copy : Bool) := (lengths ;;ₚ seed copy) ;;ₚ block resetOps

def held (i : Nat) : Prop := guard i ∨ 24≤i ∧ i≤29 ∨ i=31 ∨ i=32 ∨ i=35

structure Primed (x y : Ctrl F P) (w : Books P) (T N n : Nat) : Prop where
  keep : ∀i,held i → i<T+N ∨ T+2*N≤i → y.index i=x.index i
  data : ∀j,j+n<N/2 → j∉w.cs → pair y (T+N) j=w.link j
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  walk : y.index 20=x.index 28+x.index 22
  dict : y.index 21=T+N
  dest : y.index 23=x.index 25
  init : y.index 30=0
  addr : y.index 36=x.index 86
  mask : y.index 38=x.index 27


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem lengthsRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃y,Runs sc u lengths x y (4*x.index 22+4*x.index 1+6) ∧
      y.index 20=x.index 28+x.index 22 ∧ y.index 21=x.index 24+x.index 1 ∧
      (∀i,i≠11 → i≠20 → i≠21 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨m,p,a⟩:=runUpRun sc u x 20 28 22 1 (by decide) (by unfold guard;decide) (by decide) (by decide)
  obtain ⟨y,q,b⟩:=runUpRun sc u m 21 24 1 1 (by decide) (by unfold guard;decide) (by decide) (by decide)
  rw [a.kept _ (by decide) (by decide)] at q
  refine ⟨y,(p.seq q).mono (by omega),?_,?_,fun _ h k l=>(b.kept _ h l).trans (a.kept _ h k),
    b.val.trans a.val,b.field.trans a.field,b.res.trans a.res⟩
  · rw [b.kept _ (by decide) (by decide),a.out,Nat.mul_one]
  rw [b.out,Nat.mul_one,a.kept _ (by decide) (by decide),a.kept _ (by decide) (by decide)]

theorem primeRun (sc : Scalars P) (u : Input F P)
    (src : Dormant copy x w₀ T N n Z) (z : x.index 35=Z) (l : 49≤Z) (q : Z+17<T)
    (wide : 89≤T) (t : x.index 24=T) (dim : x.index 1=N) :
    ∃y,Runs sc u (prime copy) x y (4*x.index 22+11*N+32) ∧ Primed x y w₀ T N n := by
  obtain ⟨m,p,a,b,k,val,field,res⟩:=lengthsRun sc u x
  rw [t,dim] at b
  rw [dim] at p
  have s : Dormant copy m w₀ T N n Z:=src.keep l q (fun _ _ _=>k _ (by omega) (by omega) (by omega))
  obtain ⟨v,c,d⟩:=seedRun sc u s ((k _ (by decide) (by decide) (by decide)).trans z) l
    ((k _ (by decide) (by decide) (by decide)).trans t)
    ((k _ (by decide) (by decide) (by decide)).trans dim) b
  let y:=after sc v resetOps
  have keep (i : Nat) (h : i≠23) (e : i≠30) (f : i≠36) (r : i≠38) : y.index i=v.index i := by
    simp only [y,resetOps,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have back (i : Nat) (h : held i) (e : i<T+N ∨ T+2*N≤i) : v.index i=x.index i := by
    unfold held guard at h
    exact (d.keep _ (by omega) e).trans (k _ (by omega) (by omega) (by omega))
  have b₀ : Runs sc u (block resetOps) v y 4:=straight sc u v _
  refine ⟨y,((p.seq c).seq b₀).mono (by omega),?_,?_,d.val.trans val,d.field.trans field,d.res.trans res,
    ?_,?_,?_,rfl,?_,?_⟩
  · intro i h e
    refine (keep _ ?_ ?_ ?_ ?_).trans (back _ h e) <;>unfold held guard at h <;>omega
  · intro j g r
    exact (pairMove (N:=N) (fun _ _ _=>keep _ (by omega) (by omega) (by omega) (by omega))
      (by omega : j<N/2)).trans (d.data _ g r)
  · exact (d.keep 20 (by decide) (by omega)).trans a
  · exact (d.keep 21 (by decide) (by omega)).trans b
  · exact back 25 (by unfold held guard;decide) (by omega)
  · exact back 86 (by unfold held guard;decide) (by omega)
  exact back 27 (by unfold held guard;decide) (by omega)

#print axioms primeRun

end Ink

end Yard
end Trim
end PortGauge
