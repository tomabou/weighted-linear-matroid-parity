import PortChartGaugeBackupLoad

/-! One physical strided copy. Offset 0 preserves old/new order words and offset 1 preserves opposite labels, on disjoint interleaved backup slots. -/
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

namespace Backup
open Reroll (seek seekRun seekFee takeWord controlFloor)
variable {a₀ : Nat} {ds : List Nat} {o : Nat}

open PortChart.Replay (many manyRun)

def step (o : Nat) :=
  many 26 o ;;ₚ many 27 o ;;ₚ block [.get 28 26] ;;ₚ Form.write 28 (2-o) ;;ₚ many 26 (7-o)

structure Copied (x y : Ctrl F P) (B D o : Nat) : Prop where
  frame : Frame x y D (D+2)
  same : ∀i, i≠26→i≠27→i≠28→i≠D+o→y.index i=x.index i
  src : y.index 26=B+7
  dst : y.index 27=D+2
  data : y.index (D+o)=x.index (B+o)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem stepRun (sc : Scalars P) (u : Input F P) (ho : o≤1)
    (safe : 49≤B) (p : x.index 26=B) (d : x.index 27=D) (lo : 49≤D) :
    ∃y,Runs sc u (step o) x y 11 ∧ Copied x y B D o := by
  let a := setI x 26 (x.index 26+o)
  let b := setI a 27 (a.index 27+o)
  let c := setI b 28 (b.index (b.index 26))
  have p₁ : Runs sc u (many 26 o) x a o := manyRun sc u x _ _
  have p₂ : Runs sc u (many 27 o) a b o := manyRun sc u a _ _
  have p₃ : Runs sc u (block [.get 28 26]) b c 1 := straight sc u b _
  have z : c.index 27=D+o := by
    unfold c b a;rw [set_ne _ _ (by decide),set_eq,set_ne _ _ (by decide),d]
  have begin : b.index 26=B+o := by
    unfold b a;rw [set_ne _ _ (by decide),set_eq,p]
  have src : c.index 26=B+o := (set_ne _ _ (by decide : 26≠28)).trans begin
  obtain ⟨w,r,f,cur,raw,keep⟩ := Form.writeRun sc u 28 (2-o) z (by omega)
  let y := setI w 26 (w.index 26+(7-o))
  have pass : Runs sc u (many 26 (7-o)) w y (7-o) := manyRun sc u w _ _
  have same (i : Nat) (i₁ : i≠26) (i₂ : i≠27) (i₃ : i≠28) (i₄ : i≠D+o) :
      y.index i=x.index i := by
    unfold y
    rw [set_ne _ _ i₁,keep _ i₂ i₄]
    unfold c b a
    rw [set_ne _ _ i₃,set_ne _ _ i₂,set_ne _ _ i₁]
  refine ⟨y,(p₁.seq (p₂.seq (p₃.seq (r.seq pass)))).mono (by omega),⟨⟨?_,f.field,f.val,f.result⟩,
    same,?_,?_,?_⟩⟩
  · intro i g h;unfold fixed at g;exact same _ (by omega) (by omega) (by omega) (by omega)
  · unfold y
    rw [set_eq,keep _ (by decide) (by omega),src];omega
  · unfold y;rw [set_ne _ _ (by decide),cur];omega
  unfold y;rw [set_ne _ _ (by omega),raw]
  unfold c;rw [set_eq,begin]
  unfold b a;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]

#print axioms stepRun

end Backup
end Trim
end PortGauge
