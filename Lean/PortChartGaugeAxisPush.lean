import PortChartGaugeBackupActual
import PortStripsLayout

/-! A physical output writer and a membership-controlled append. The lookup uses the raw walk, not a precomputed bitmap or an assumed bound on labels. -/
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

theorem appendRaw (a : Raw x X xs) (b : Raw x (X+xs.length) ys) : Raw x X (xs++ys) := by
  induction xs generalizing X with
  | nil=>simpa using b
  | cons i xs ih=>
    rw [List.length_cons,show X+(xs.length+1)=X+1+xs.length by omega] at b
    exact ⟨a.1,ih a.2 b⟩

structure Sent (x y : Ctrl F P) (X : Nat) (xs : List Nat) : Prop where
  frame : Patch x y X (X+xs.length)
  raw : Raw y X xs
  dst : y.index 27=X+xs.length

theorem Sent.combine (a : Sent x y X xs) (b : Sent y z (X+xs.length) ys)
    (lo : 49≤X) : Sent x z X (xs++ys) := by
  refine ⟨?_,appendRaw ?_ b.raw,?_⟩
  · rw [List.length_append,←Nat.add_assoc]
    exact a.frame.append b.frame (by omega) (by omega)
  · exact rawMove a.raw (fun _ l r=>b.frame.high (by omega) (.inl r))
  rw [b.dst,List.length_append,Nat.add_assoc]

theorem Sent.start (a : Patch x y X X) (cnt : y.index 27=X) : Sent x y X [] :=
  ⟨a,trivial,cnt⟩

theorem Sent.prefix (a : Patch x y X X) (b : Sent y z X xs) : Sent x z X xs :=
  ⟨a.append b.frame (by omega) (by omega),b.raw,b.dst⟩

def candidate (tag : Bool) (ys : List Nat) (i : Nat) :=
  if decide (i∈ys)=tag then [i] else []

def choose (tag : Bool) :=
  if tag then equal 28 31 (write 28 1) skip else equal 28 31 skip (write 28 1)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem chooseRun (sc : Scalars P) (u : Input F P) (tag : Bool)
    (out : x.index 27=X) (cur : x.index 28=i)
    (m : x.index 31=if i∈ys then i else i+1) (lo : 49≤X) :
    ∃ y,Runs sc u (choose tag) x y 5 ∧ Sent x y X (candidate tag ys i) ∧
      y.index 36=x.index 36 ∧ y.index 37=x.index 37 := by
  have blank := Sent.start (Patch.refl x X X) out
  obtain ⟨z,p,f,s,e,g⟩ := writeRun sc u 28 1 out lo
  have sent : Sent x z X [i] := ⟨f,⟨e.trans cur,trivial⟩,s⟩
  have a := g 36 (by decide) (by omega)
  have b := g 37 (by decide) (by omega)
  by_cases h : i∈ys
  · rw [ite_eq_left h] at m
    have same := cur.trans m.symm
    cases tag
    · simp only [choose,candidate,decide_eq_true h,Bool.false_eq_true,ite_false,Bool.true_eq_false]
      exact ⟨x,(Runs.eq same (Runs.skip sc u x) (write 28 1)).mono (by decide),blank,rfl,rfl⟩
    simp only [choose,candidate,decide_eq_true h,ite_true]
    exact ⟨z,(Runs.eq same p skip).mono (by decide),sent,a,b⟩
  rw [ite_eq_right h] at m
  have diff : x.index 28≠x.index 31 := by omega
  cases tag
  · simp only [choose,candidate,decide_eq_false h,Bool.false_eq_true,ite_false,ite_true]
    exact ⟨z,(Runs.ne diff p skip).mono (by decide),sent,a,b⟩
  simp only [choose,candidate,decide_eq_false h,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨x,(Runs.ne diff (Runs.skip sc u x) (write 28 1)).mono (by decide),blank,rfl,rfl⟩

#print axioms chooseRun

end Axis
end Trim
end PortGauge
