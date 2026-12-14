import PortChartGaugeRiseFoci

/-! Orient the new dummy pair by the post-press row roster. All five possible encoded states are handled; the orientation is not guessed from endpoint order. -/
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

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

variable {past : Nat→Nat}
open PortSignedCap (exclude)

namespace Repair
variable {a' b' t' m' h' n' : Nat} {ptr orig aux : Nat→Nat} {α : Ctrl F P}

open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open ForestLine.Executable (Desk)
open PortSeat (Locator freshMask table)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
namespace Rise
variable {m r' b k₁ v₁' prim raw p₁ t₀ : Nat} {x₀ : Ctrl F P}

open PortRoster (Slot)
def orient (s : Slot) (k : Nat) : Nat×Nat :=
  if s.rows false then (2*k,2*k+1) else (2*k+1,2*k)

def leftOps := block [.mov 20 18,.mov 21 18,.inc 21]
def rightOps := block [.mov 20 18,.mov 21 18,.inc 20]
def compareCode := fork (.le 17 10) rightOps (fork (.le 17 13) leftOps
  (fork (.le 17 14) rightOps (fork (.le 17 16) leftOps rightOps)))

def allocated (x : Ctrl F P) (s : Slot) : Ctrl F P :=
  let m:=setI x 20 (x.index 18)
  let a:=setI m 21 (m.index 18)
  if s.rows false then setI a 21 (a.index 21+1) else setI a 20 (a.index 20+1)

theorem allocated.keep (x : Ctrl F P) (s : Slot) (i : Nat) (e : i≠20 ∧ i≠21) :
    (allocated x s).index i=x.index i := by
  unfold allocated;split <;> repeat rw [set_ne _ _ (by omega)]

theorem allocated.left (x : Ctrl F P) (s : Slot) (e : x.index 18=2*k) :
    (allocated x s).index 20=(orient s k).1 := by
  cases s <;>simp [allocated,orient,Slot.rows,setI,put,e]

theorem allocated.right (x : Ctrl F P) (s : Slot) (e : x.index 18=2*k) :
    (allocated x s).index 21=(orient s k).2 := by
  cases s <;>simp [allocated,orient,Slot.rows,setI,put,e]


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem compareRun (sc : Scalars P) (u : Input F P) (s : Slot) (code : x.index 17=s.code)
    (a : x.index 10=0) (b : x.index 13=1) (c : x.index 14=2) (d : x.index 16=3) :
    Runs sc u compareCode x (allocated x s) 11 := by
  have l : Runs sc u leftOps x (allocated x .row) 3 :=
    straight sc u x [.mov 20 18,.mov 21 18,.inc 21]
  have r : Runs sc u rightOps x (allocated x .col) 3 :=
    straight sc u x [.mov 20 18,.mov 21 18,.inc 20]
  cases s
  · exact (Runs.yes (d:=.le 17 10) (by rw [test,code,a];decide) r _).mono (by decide)
  · exact (Runs.no (d:=.le 17 10) (by rw [test,code,a];decide)
      (Runs.yes (d:=.le 17 13) (by rw [test,code,b];decide) l _) _).mono (by decide)
  · exact (Runs.no (d:=.le 17 10) (by rw [test,code,a];decide)
      (Runs.no (d:=.le 17 13) (by rw [test,code,b];decide)
        (Runs.yes (d:=.le 17 14) (by rw [test,code,c];decide) r _) _) _).mono (by decide)
  · exact (Runs.no (d:=.le 17 10) (by rw [test,code,a];decide)
      (Runs.no (d:=.le 17 13) (by rw [test,code,b];decide)
       (Runs.no (d:=.le 17 14) (by rw [test,code,c];decide)
         (Runs.yes (d:=.le 17 16) (by rw [test,code,d];decide) l _) _) _) _).mono (by decide)
  exact Runs.no (d:=.le 17 10) (by rw [test,code,a];decide)
    (Runs.no (d:=.le 17 13) (by rw [test,code,b];decide)
      (Runs.no (d:=.le 17 14) (by rw [test,code,c];decide)
        (Runs.no (d:=.le 17 16) (by rw [test,code,d];decide) r _) _) _) _

#print axioms compareRun

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
