import PortChartGaugeYardSpill
import PortChartGaugeYardExtra

/-! Install the entire header at the measured addresses. Preserve the preexisting shadow and ordered-strip pointers. Reserve one independent selector-log pointer at offset +17. -/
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

open PortChart.Replay (many manyRun)
def storeEnd := many 35 4 ;;ₚ block [.save 35 42]
def pin := seekEnd ;;ₚ storeEnd
def finish := lengths ;;ₚ issue ;;ₚ pin
def finishFee (n : Nat) := 31*physical n+18+(26+(2+squareFee (physical n)+2+5))

structure Stamp (x y : Ctrl F P) (Z : Nat) : Prop where
  ix : ∀i,guard i → i<Z ∨ Z+13≤i → i≠Z+17 → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem storeEndRun (sc : Scalars P) (u : Input F P) (atEnd : x.index 35=Z+13)
    (high : x.index 42=A) :
    ∃y,Runs sc u storeEnd x y 5 ∧ y.index (Z+17)=A ∧
      (∀i,i≠35 → i≠Z+17 → y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  let m:=setI x 35 (x.index 35+4)
  let y:=setI m (m.index 35) (m.index 42)
  have pos : m.index 35=Z+17 := by unfold m;rw [set_eq,atEnd]
  have p : Runs sc u (block [.save 35 42]) m y 1 := straight sc u _ _
  refine ⟨y,(manyRun sc u x 35 4).seq p,?_,?_,rfl,rfl,rfl⟩
  · unfold y
    rw [pos,set_eq]
    exact high
  intro i h k
  unfold y
  rw [pos,set_ne _ _ k]
  exact set_ne _ _ h

theorem pinRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=N) (label : x.index 27=R) (atEnd : x.index 35=Z+13) :
    ∃y,Runs sc u pin x y (2+squareFee N+2+5) ∧ y.index (Z+17)=R+N*N ∧
      (∀i,guard i → i≠Z+17 → y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  obtain ⟨z,p,f,g,k⟩:=seekEndRun sc u dim label
  obtain ⟨y,b,a,h,c,d,e⟩:=storeEndRun sc u ((k _ (by decide) (by decide)).trans atEnd) g
  exact ⟨y,p.seq b,a,fun i r s=>(h _ (by unfold guard at r;omega) s).trans (f.keep _ r),
    c.trans f.field,d.trans f.val,e.trans f.res⟩

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem finishRun (ok : h.Contact sc u) (even : u.m%2=0)
    (short : (rack h.board).axes.length≤physical u.n)
    (old : Counted t u R h.board.old.length h.board.new.length x) :
    let p := allocate t u R h.board
    ∃ y,Runs sc u finish x y (finishFee u.n) ∧ Stamp x y (control t u.n) ∧
      Words y (control t u.n) p ∧ y.index (control t u.n+17)=p.A := by
  intro p
  obtain ⟨v,b,g,f⟩:=lengthsRun ok even short old
  obtain ⟨m,c,a,word⟩:=issueRun sc f
  have le:=Reroll.controlFloor t u.n
  have dim : m.index 1=physical u.n := (a.hold _ (by decide) (by omega)).trans
    ((g.keep _ (by unfold guard;omega)).trans old.dim)
  have label : m.index 27=p.R := (a.hold _ (by decide) (by omega)).trans f.masks
  obtain ⟨y,d,e,hold,field,val,res⟩:=pinRun sc u dim label a.endAt
  refine ⟨y,b.seq (c.seq d),⟨?_,field.trans (a.mem.trans g.field),val.trans (a.val.trans g.val),
    res.trans (a.res.trans g.res)⟩,PortTwin.Masks.wordsKeep word ?_,?_⟩
  · intro i hf h0 h1
    exact (hold _ hf h1).trans ((a.hold _ (by unfold guard at hf;omega) h0).trans (g.keep _ hf))
  · intro i l r
    exact hold _ (.inr (.inr (by omega))) (by omega)
  rw [e]
  unfold p allocate layout
  dsimp only [endBox]
  omega

#print axioms pinRun
#print axioms finishRun

end Yard
end Trim
end PortGauge
