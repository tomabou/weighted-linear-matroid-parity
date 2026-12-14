import PortChartGaugeAxisStrip

/-! Invoke a stable subsequence scan at the header for any one of the four logical side strips. -/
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

namespace Axis
open PortChart.Replay (many manyRun)
open Form (write writeRun)
open Backup (tape)
variable {a₀ : Nat} {ds : List Nat} {o : Nat} {tag side : Bool}

open PortStrips (base output Strip slabBounds)
def select (k : Nat) := block [.mov 35 12] ;;ₚ many 35 (2*k) ;;ₚ
  block [.get 36 35,.inc 35,.get 37 35]
def issue (k : Nat) (tag : Bool) := select k ;;ₚ strip tag
def issueFee (k len n : Nat) := 1+(2*k+3)+stripFee len n

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem selectRun (sc : Scalars P) (u : Input F P) (k : Nat)
    (read : x.index 12=J) (lo : 49≤J) (X : Nat) :
    ∃y,Runs sc u (select k) x y (1+(2*k+3)) ∧ Patch x y X X ∧ y.index 27=x.index 27 ∧
      y.index 36=x.index (J+2*k) ∧ y.index 37=x.index (J+2*k+1) := by
  let m := setI x 35 (x.index 12)
  let v := setI m 35 (m.index 35+2*k)
  let z := setI v 36 (v.index (v.index 35))
  let y := after sc v [.get 36 35,.inc 35,.get 37 35]
  have p : Runs sc u (block [.mov 35 12]) x m 1 := straight sc u _ _
  have q : Runs sc u (many 35 (2*k)) m v (2*k) := manyRun sc u _ _ _
  have g : Runs sc u (block [.get 36 35,.inc 35,.get 37 35]) v y 3 := straight sc u _ _
  have addr : v.index 35=J+2*k := congrArg (·+2*k) read
  have keep (i : Nat) (d₁ : i≠35) (d₂ : i≠36) (d₃ : i≠37) : y.index i=x.index i := by
    simp only [y,after,act];rw [set_ne _ _ d₃,set_ne _ _ d₁,set_ne _ _ d₂]
    unfold v m;rw [set_ne _ _ d₁,set_ne _ _ d₁]
  refine ⟨y,p.seq (q.seq g),⟨?_,rfl,rfl,rfl⟩,keep 27 (by decide) (by decide) (by decide),?_,?_⟩
  · intro i h _;unfold Form.fixed at h;exact keep i (by omega) (by omega) (by omega)
  · change v.index (v.index 35)=_
    rw [addr];unfold v m;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  change (setI z 35 (z.index 35+1)).index (z.index 35+1)=_
  have dz : z.index 35=J+2*k := addr
  rw [dz,set_ne _ _ (by omega)];unfold z v m
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]

theorem issueRun (sc : Scalars P) (tag : Bool)
    (a : Strip t u R k xs x) (pos : 0<u.n) (bound : k<4)
    (read : x.index 12=base u.n R) (lo : 49≤base u.n R) (hi : output u.n R≤X)
    (walk : Walk x K ys) (out : x.index 27=X) (sep : K+ys.length≤X) :
    ∃ y,Runs sc u (issue k tag) x y (issueFee k ys.length xs.length) ∧
      Sent x y X (filtered tag ys xs) := by
  obtain ⟨m,p,f,c,src,target⟩ := selectRun sc u k read lo X
  obtain ⟨start,stop⟩ := slabBounds (R:=R) pos bound
  have low := a.low
  have high := a.high
  have e := a.size
  have s := (tapeOfStrip a.block).move (y:=m) (by decide)
    (fun _ l r=>f.high (by omega) (by omega))
  obtain ⟨y,q,z⟩ := stripRun sc u tag (walk.keep f sep) (c.trans out) sep src (target.trans e) s
    (by omega) (by omega)
  exact ⟨y,p.seq q,Sent.prefix f z⟩

#print axioms issueRun

end Axis
end Trim
end PortGauge
