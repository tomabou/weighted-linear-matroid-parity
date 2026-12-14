import PortChartGaugeYardSource

/-! Dense dictionary of old links. The run has linear cost per retained cut; the two passes are disjoint in key selection. -/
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

def pair (x : Ctrl F P) (O i : Nat) := (x.index (O+2*i),x.index (O+2*i+1))

theorem pairMove (h : ∀j,O≤j → j<O+N → y.index j=x.index j) (small : i<N/2) :
    pair y O i=pair x O i := by
  rw [pair,h _ (by omega) (by omega),h _ (by omega) (by omega)]
  rfl

def saveOps : List Atom := [.save 41 12,.inc 41,.save 41 13]
def note := runUp 41 21 14 2 ;;ₚ block saveOps

structure Noted (x y : Ctrl F P) (w : Books P) (O k : Nat) : Prop where
  pairAt : ∀i,pair y O i=if i=k then w.link k else pair x O i
  keep : ∀i,i≠11 → i≠41 → i<O ∨ O+2*k+2≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem noteRun (sc : Scalars P) (u : Input F P)
    (src : Loaded x w₀ k Q M) (ptr : x.index 21=O) (low : 49≤O) :
    ∃y,Runs sc u note x y (k*5+6) ∧ Noted x y w₀ O k := by
  obtain ⟨m,p,a⟩:=runUpRun sc u x 41 21 14 2 (by decide) (by unfold guard;decide)
    (by decide) (by decide)
  rw [src.name] at p a
  let y:=after sc m saveOps
  have d : m.index 41=O+2*k := by rw [a.out,ptr,Nat.mul_comm k 2]
  have e := (a.kept _ (by decide) (by decide)).trans src.first
  have f := (a.kept _ (by decide) (by decide)).trans src.second
  have keep (i : Nat) (r : i≠11) (s : i≠41) (l : i≠O+2*k) (h : i≠O+2*k+1) :
      y.index i=x.index i := by
    simp [y,saveOps,after,act,setI,put,d,show 41≠O+2*k by omega,s,l,h,a.kept _ r s]
  refine ⟨y,p.seq (straight sc u m saveOps),?_,fun i r s h=>keep i r s (by omega) (by omega),
    a.val,a.field,a.res⟩
  intro i
  by_cases c : i=k
  · rw [ite_eq_left c,c]
    simp [pair,y,saveOps,after,act,setI,put,d,e,f,show 41≠O+2*k by omega,show O+2*k≠41 by omega,
      show 13≠O+2*k by omega]
  rw [ite_eq_right c,pair,keep _ (by omega) (by omega) (by omega) (by omega),
    keep _ (by omega) (by omega) (by omega) (by omega)]
  rfl

#print axioms noteRun

end Ink

end Yard
end Trim
end PortGauge
