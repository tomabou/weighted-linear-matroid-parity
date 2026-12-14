import PortChartGaugeYardGate
import PortRoleAddress

/-! Recover the actual arena root and advance its scratch copy by 896N²w literal increments. The former free pointer and all chart, ballot, roster and clone words survive. -/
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

open PortScanGrow (Gain Performs times timesRun)

def grow := times 13 (times 12 (hop 2 5 896))
def growFee (N w : Nat) := N*(N*((w*(896+3)+2)+3)+2+3)+2
def setup (t : Table) := PortRole.recover t ;;ₚ block [.mov 37 2,.mov 2 36]
def turn := block [.mov 24 2,.mov 2 37]
def start (t : Table) := (setup t ;;ₚ grow) ;;ₚ turn
def price (n : Nat) := PortScanMeta.fee (physical n)+3+growFee (physical n) (width n)+2

def guard (i : Nat) := i<10 ∨ i=22 ∨ 49≤i

structure Same (x y : Ctrl F P) : Prop where
  keep : ∀ i, guard i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Same.trans (h : Same x y) (k : Same y z) : Same x z :=
  ⟨fun i g=>(k.keep _ g).trans (h.keep i g),k.field.trans h.field,k.val.trans h.val,
    k.res.trans h.res⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem growRun (sc : Scalars P) (u : Input F P) (N w : Nat) :
    Performs sc u N w 14 (pulse N w) (growFee N w) grow := by
  apply timesRun (by decide : 11≤13)
  apply timesRun (by decide : 11≤12)
  intro x _ inner
  have p := hopRun sc u x 2 5 896 (by decide) (by decide) (by decide)
  rw [inner] at p
  refine ⟨_,p,?_,?_,rfl,rfl,rfl⟩
  · rw [jumped,set_ne _ _ (by decide),set_eq]
  · intro i hi low
    rw [jumped,set_ne _ _ (by omega),set_ne _ _ hi]

theorem startRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n) (width₀ : x.index 5=width u.n) :
    ∃y, Runs sc u (start t) x y (price u.n) ∧ Same x y ∧ y.index 24=roof u.n R := by
  obtain ⟨v,r,g,f,k⟩ := PortRole.recoverRun sc sp
  let m := setI (setI v 37 (v.index 2)) 2 (v.index 36)
  have p : Runs sc u (block [.mov 37 2,.mov 2 36]) v m 2 := straight sc u v _
  have atM (i : Nat) (h : i≠2) (l : i<10 ∨ i=22 ∨ 49≤i) : m.index i=x.index i := by
    unfold m
    rw [set_ne _ _ h,set_ne _ _ (by omega)]
    rcases l with d|d|d
    · exact g.same i (.inl d)
    · exact k i (by omega) (by omega)
    exact k i (by omega) (by omega)
  obtain ⟨z,b,d⟩ := growRun sc u (physical u.n) (width u.n) m
    ((atM _ (by decide) (by omega)).trans dim) ((atM _ (by decide) (by omega)).trans width₀)
  let y := setI (setI z 24 (z.index 2)) 2 (z.index 37)
  have endStep : Runs sc u turn z y 2 := straight sc u z [.mov 24 2,.mov 2 37]
  refine ⟨y,((r.seq p).seq b).seq endStep,⟨?_,d.field.trans g.field,d.val.trans g.val,
    d.res.trans g.res⟩,?_⟩
  · intro i hi
    unfold guard at hi
    unfold y
    by_cases e : i=2
    · rw [e,set_eq,d.fixed 37 (by decide) (by decide)]
      unfold m
      rw [set_ne _ _ (by decide),set_eq,g.same _ (by decide)]
    rw [set_ne _ _ e,set_ne _ _ (by omega),d.fixed _ e (by omega)]
    exact atM i e hi
  unfold y
  rw [set_ne _ _ (by decide),set_eq,d.total]
  unfold m
  rw [set_eq,f,a.first]
  rfl

theorem growth (hn : 0<n) : price n ≤ 1200*(physical n*(physical n*width n)) := by
  have m : 0<physical n := Nat.mul_pos (by decide : 0<64) hn
  have w := FiveBound.width_pos hn
  have r := Nat.mul_le_mul_left (physical n)
    (show width n*(896+3)+2+3≤904*width n by omega)
  rw [Nat.mul_left_comm (physical n) 904] at r
  have g := Nat.mul_pos m w
  have s := Nat.mul_le_mul_left (physical n)
    (show physical n*(width n*(896+3)+2+3)+2+3≤909*(physical n*width n) by omega)
  rw [Nat.mul_left_comm (physical n) 909] at s
  have f := facts hn
  unfold price growFee PortScanMeta.fee
  omega

#print axioms startRun
#print axioms growth

end Yard
end Trim
end PortGauge
