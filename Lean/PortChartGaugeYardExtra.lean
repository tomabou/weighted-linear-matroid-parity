import PortChartGaugeYardGrow

/-! One extra control word and two N-word index bands are available for a write-only selector log, outside all resident handoff data and below the continuation stripe. -/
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


theorem extra (R : Nat) (hn : 0<n) :
    endBox n R+3*physical n≤limit n R := by
  have f := facts hn
  have q : PortScanGrow.capacity (physical n) (width n)=
      1024*(physical n*(physical n*width n)) := by
    rw [PortScanGrow.capacity,PortScanGrow.factor,Nat.mul_comm (width n) 1024,
      Nat.mul_left_comm (physical n) 1024,Nat.mul_left_comm (physical n) 1024]
  unfold limit endBox roof
  rw [q,pulseEq]
  omega

variable [Field F]
theorem lowExtra (b : Live t u s x)
    (pad : PortFreshBank.top t u+8≤x.index (header t+1)) :
    control t u.n+18≤x.index 2 := by
  have d := Reroll.dimensions b
  have fat : 64≤physical u.n := by unfold physical;omega
  have z := Nat.mul_le_mul_right (physical u.n) fat
  have h : key t u.n≤PortFreshBank.top t u := (PortScanArena.below t u).2.2.2
  unfold Reroll.control
  omega

open PortScanGrow (Gain Performs times timesRun)
def square := times 12 (hop 2 1 1)
def squareFee (N : Nat) := N*(N*4+2+3)+2
def seekEnd := (block [.mov 43 2,.mov 2 27] ;;ₚ square) ;;ₚ block [.mov 42 2,.mov 2 43]

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem squareRun (sc : Scalars P) (u : Input F P) (N w : Nat) :
    Performs sc u N w 13 (N*N) (squareFee N) square := by
  apply timesRun (by decide : 11≤12)
  intro x dim _
  have p := hopRun sc u x 2 1 1 (by decide) (by decide) (by decide)
  rw [dim] at p
  refine ⟨_,p,?_,?_,rfl,rfl,rfl⟩
  · rw [jumped,set_ne _ _ (by decide),set_eq,Nat.mul_one]
  · intro i hi low;rw [jumped,set_ne _ _ (by omega),set_ne _ _ hi]

theorem seekEndRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=N) (label : x.index 27=R) :
    ∃ y,Runs sc u seekEnd x y (2+squareFee N+2) ∧
      Same x y ∧ y.index 42=R+N*N ∧ ∀i,13≤i → i<42 → y.index i=x.index i := by
  let m:=setI (setI x 43 (x.index 2)) 2 (x.index 27)
  have f : Runs sc u (block [.mov 43 2,.mov 2 27]) x m 2 := straight sc u x _
  obtain ⟨z,q,p⟩:=squareRun sc u N (x.index 5) m dim rfl
  let y:=setI (setI z 42 (z.index 2)) 2 (z.index 43)
  have w : Runs sc u (block [.mov 42 2,.mov 2 43]) z y 2 := straight sc u z _
  have g (i : Nat) (h : i<10 ∨ 13≤i ∧ i<42 ∨ 49≤i) : y.index i=x.index i := by
    unfold y
    by_cases hi : i=2
    · rw [hi,set_eq,p.fixed _ (by decide) (by decide)]
      unfold m
      rw [set_ne _ _ (by decide),set_eq]
    rw [set_ne _ _ hi,set_ne _ _ (by omega),p.fixed _ hi (by omega)]
    unfold m
    rw [set_ne _ _ hi,set_ne _ _ (by omega)]
  refine ⟨y,(f.seq q).seq w,⟨fun _ h=>g _ (by unfold guard at h;omega),
    p.field,p.val,p.res⟩,?_,fun _ l r=>g _ (by omega)⟩
  unfold y
  rw [set_ne _ _ (by decide),set_eq,p.total]
  unfold m
  rw [set_eq,label]

#print axioms lowExtra
#print axioms extra
#print axioms seekEndRun

end Yard
end Trim
end PortGauge
