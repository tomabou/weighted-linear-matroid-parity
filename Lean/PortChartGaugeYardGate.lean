import PortChartGaugeYardPlan

/-! The low call descriptor fits between the paid ordinary bank and the live scan root. Its room follows from the actual old matrix, not an assumed gap at job creation. -/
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

theorem packets (R : Nat) (hn : 0<n) (hl : L≤2*physical n) (hq : Q≤physical n*physical n) :
    R+PortScanArena.footprint (physical n) L Q≤vault n R := by
  have f := PortScanArena.fixed (N:=physical n) (Nat.mul_pos (by decide : 0<64) hn) hl
  have g := beforeVault R hn hl hq
  unfold PortScanArena.footprint
  unfold used at g
  omega

theorem low (sp : PortFreshBank.Space t u x) :
    PortFreshBank.top t u+8+25*physical u.n≤control t u.n := by
  have k := archiveDir t u.n
  change archive t u.n=key t u.n+2 at k
  rw [Reroll.control,PortFreshBank.top,PortFreshBank.available u sp.even]
  have m := sp.legal
  unfold PortFreshBank.base extent positions queueBase PortChart.flags
  rw [k]
  unfold count physical Input.n at *
  omega

variable [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem free (b : Live t u s x)
    (pad : PortFreshBank.top t u+8≤x.index (header t+1)) :
    control t u.n+17≤x.index 2 := by
  have d := Reroll.dimensions b
  have fat : 64≤physical u.n := by unfold physical;omega
  have z := Nat.mul_le_mul_right (physical u.n) fat
  have h : key t u.n≤PortFreshBank.top t u := (PortScanArena.below t u).2.2.2
  unfold Reroll.control
  omega

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem starts (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (sp : PortFreshBank.Space a.tab u x)
    (pad : PortFreshBank.top a.tab u+8≤x.index (header a.tab+1))
    (b : Live a.tab u s x) :
    ∃ y,Runs sc u (PortScanArena.cmd a) x y (PortScanArena.fee a u.n) ∧
      Live a.tab u (FiveStore.reset s) y ∧ Arena a.tab u (x.index 2) y ∧
      PortScanArena.Frame a.tab u x y ∧ y.index (PortFreshBank.top a.tab u+2)=x.index 2 ∧
      PortFreshBank.top a.tab u+8+25*physical u.n≤control a.tab u.n ∧
      control a.tab u.n+17≤x.index 2 := by
  obtain ⟨y,o,f,c,p,h⟩ := PortScanArena.run a sc sp pad b
  exact ⟨y,o,f,c,p,h,low sp,free b pad⟩

#print axioms packets
#print axioms starts

end Yard
end Trim
end PortGauge
