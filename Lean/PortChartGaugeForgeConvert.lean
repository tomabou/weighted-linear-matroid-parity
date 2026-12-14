import PortChartGaugeDropPaid

/-! Linear reconstruction of absolute mark pointers. Compare each axis with the raw donor of its own block; convert it in place if equal. A converted pointer cannot compare equal to any later raw donor code. -/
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
open PortSignedCap (Advanced)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
set_option linter.unusedSectionVars false

namespace Forge
open PortArm (Slots)
open PortRoster.Stem (encode)
variable {func : Nat→Nat}

def now (U i : Nat) : Option Nat→Nat
  | none=>0
  | some d=>if d<i then U+d else d+1

theorem initial (U : Nat) (o : Option Nat) : now U 0 o=encode o := by
  cases o <;>simp [now,encode]

theorem final (h : Bounded N ms) (U : Nat) (l : i<N) :
    now U N (ms i)=role U (ms i) := by
  cases e : ms i with
  | none=>rfl
  | some d=>simp [now,role,h _ l _ e]

theorem progress (o : Option Nat) (p : i<N) (l : N<U) :
    now U (i+1) o=if i+1=now U i o then U+i else now U i o := by
  cases o with
  | none=>simp [now]
  | some d=>simp only [now];grind

theorem skipped (g : func i≠j) (anchored : ∀j i,ms j=some i→func i=j) :
    now U (i+1) (ms j)=now U i (ms j) := by
  cases e : ms j with
  | none=>rfl
  | some d=>
    have nd : i≠d:=fun t=>g (by rw [t];exact anchored j d e)
    simp only [now];grind

def inspect := block [.get 35 30,.get 36 35]
def publish := block [.save 35 32]
def pass := block []
def check := fork (.le 31 36) (fork (.le 36 31) publish pass) pass
def walk := block [.inc 30,.inc 30,.inc 31,.inc 32]
def run := (inspect ;;ₚ check) ;;ₚ walk
def rounds := loop (.le 33 31) run

def live (i : Nat) := i<30 ∨ 36<i

structure Wrote (x y : Ctrl F P) (L : Nat) : Prop where
  word : y.index L=if x.index 31=x.index L then x.index 32 else x.index L
  next : y.index 30=x.index 30+2
  axis : y.index 31=x.index 31+1
  addr : y.index 32=x.index 32+1
  stop : y.index 33=x.index 33
  keep : ∀i,live i→i≠L→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem checkRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    Runs sc u check x (if x.index 31=x.index 36 then setI x (x.index 35) (x.index 32)
      else x) 4 := by
  by_cases l : x.index 31≤x.index 36
  · by_cases e : x.index 36≤x.index 31
    · rw [ite_eq_left (by omega)]
      exact (Runs.yes (d:=.le 31 36) l (Runs.yes (d:=.le 36 31) e
        (straight sc u x [.save 35 32]) _) _).mono (by decide)
    rw [ite_eq_right (by omega)]
    exact (Runs.yes (d:=.le 31 36) l (Runs.no (d:=.le 36 31) e
      (straight sc u x []) _) _).mono (by decide)
  rw [ite_eq_right (by omega)]
  exact (Runs.no (d:=.le 31 36) l (straight sc u x []) _).mono (by decide)

theorem runStep (sc : Scalars P) (u : Input F P) (h : x.index (x.index 30)=L)
    (low : 49≤L) :
    ∃ y,Runs sc u run x y 10 ∧ Wrote x y L := by
  let z:=after sc x [.get 35 30,.get 36 35]
  let m:=if z.index 31=z.index 36 then setI z (z.index 35) (z.index 32) else z
  let y:=after sc m [.inc 30,.inc 30,.inc 31,.inc 32]
  have a : Runs sc u inspect x z 2:=straight sc u x _
  have b : Runs sc u check z m 4:=checkRun sc u z
  have c : Runs sc u walk m y 4:=straight sc u m _
  have read : z.index 36=x.index L:=by simp [z,after,act,setI,put,h,show L≠35 by omega]
  have loc : z.index 35=L:=by simp [z,after,act,setI,put,h]
  have old (i : Nat) (l : i≠35) (r : i≠36) : z.index i=x.index i:=by
    simp [z,after,act,setI,put,l,r]
  have saved (i : Nat) (l : i≠35) (r : i≠36) (k : i≠L) : m.index i=x.index i:=by
    unfold m;split
    · rw [loc,set_ne _ _ k,old _ l r]
    exact old _ l r
  have atL : m.index L=if x.index 31=x.index L then x.index 32 else x.index L := by
    unfold m;rw [read,loc,old 31 (by decide) (by decide),old 32 (by decide) (by decide)]
    split
    · rw [set_eq]
    exact old _ (by omega) (by omega)
  refine ⟨y,(a.seq b).seq c,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [y,after,act,setI,put,show L≠30 by omega,show L≠31 by omega,show L≠32 by omega] using atL
  · simp [y,after,act,setI,put,saved 30 (by decide) (by decide) (by omega)]
  · simp [y,after,act,setI,put,saved 31 (by decide) (by decide) (by omega)]
  · simp [y,after,act,setI,put,saved 32 (by decide) (by decide) (by omega)]
  · simpa [y,after,act,setI,put] using saved 33 (by decide) (by decide) (by omega)
  · intro i e k
    unfold live at e
    simpa [y,after,act,setI,put,show i≠30 by omega,show i≠31 by omega,show i≠32 by omega]
      using saved i (by omega) (by omega) k
  all_goals simp only [y,m,z,after,act];split <;>rfl

#print axioms runStep
end Forge

end Repair

end Files
end Yard
end Trim
end PortGauge
