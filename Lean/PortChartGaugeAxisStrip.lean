import PortChartGaugeAxisSelect

/-! Stable subsequences from the literal three-word strips. Both take and stay agree with their logical functions and are invariant under a permutation of the supplied walk. -/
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

open ParityBare (take stay)
open PortStrips (stream three base output)

def filtered (tag : Bool) (ys xs : List Nat) :=
  if tag then take xs ys else stay xs ys

theorem filtered.cons (tag : Bool) (ys xs : List Nat) (i : Nat) :
    filtered tag ys (i::xs)=candidate tag ys i ++ filtered tag ys xs := by
  by_cases e : i∈ys <;> cases tag <;> simp [filtered,candidate,take,stay,e]

theorem filtered.swap (tag : Bool) (xs : List Nat) (p : ys.Perm ds) :
    filtered tag ys xs=filtered tag ds xs := by
  induction xs with
  | nil=>cases tag <;>rfl
  | cons i xs ih=>
    rw [filtered.cons,filtered.cons,ih]
    simp only [candidate,p.mem_iff]

theorem tapeOfStrip (v : PeelArray.Block x.index B (stream t u R xs)) : tape x 3 0 B xs := by
  induction xs generalizing B with
  | nil=>trivial
  | cons i xs ih=>
    change x.index B=i ∧ x.index (B+1)=_ ∧ x.index (B+2)=_ ∧
      PeelArray.Block x.index (B+3) (stream t u R xs) at v
    exact ⟨v.1,ih v.2.2.2⟩

def strip (tag : Bool) := loop (.le 37 36) (examine tag)
def stripFee (len n : Nat) := n*(7*len+15)+1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem stripRun (sc : Scalars P) (u : Input F P) (tag : Bool)
    (walk : Walk x K ys) (out : x.index 27=X) (sep : K+ys.length≤X)
    (begin : x.index 36=B) (last : x.index 37=B+3*xs.length)
    (read : tape x 3 0 B xs) (lo : 49≤B) (high : B+3*xs.length≤X) :
    ∃ y,Runs sc u (strip tag) x y (stripFee ys.length xs.length) ∧
      Sent x y X (filtered tag ys xs) := by
  induction xs generalizing x X B with
  | nil=>
    have endP : test x (.le 37 36) := by rw [test,begin,last];simp
    have z : filtered tag ys []=[] := by cases tag <;>rfl
    rw [z]
    exact ⟨x,(Runs.stop sc u endP (examine tag)).mono (by simp [stripFee]),
      Sent.start (Patch.refl _ _ _) out⟩
  | cons i xs ih=>
    rw [List.length_cons] at last high ⊢
    have go : ¬test x (.le 37 36) := by rw [test,begin,last];omega
    obtain ⟨m,p,f,c,e⟩ := examineRun sc u tag walk out begin read.1 sep
    have endP : m.index 37=B+3+3*xs.length := by rw [e,last];omega
    have tab : tape m 3 0 (B+3) xs := read.2.move (by decide)
      (fun _ l h=>f.frame.high (by omega) (by omega))
    obtain ⟨y,q,g⟩ := ih (walk.keep f.frame sep) f.dst (by omega) c endP tab (by omega) (by omega)
    rw [filtered.cons]
    exact ⟨y,(Runs.again go p q).mono (by unfold stripFee;rw [Nat.succ_mul xs.length (7*ys.length+15)];omega),
      f.combine g (by omega)⟩

#print axioms stripRun

end Axis
end Trim
end PortGauge
