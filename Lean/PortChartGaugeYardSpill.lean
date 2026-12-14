import PortChartGaugeYardCounters

/-! Write exactly the thirteen descriptor words from staged register values, not from a semantic address oracle. -/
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


def spill : List Nat→Cmd
  | []=>skip
  | j::js=>block [.save 35 j,.inc 35] ;;ₚ spill js

def sources : List Nat := [33,34,25,29,24,38,39,26,40,41,26,27,28]
def issue := spill sources

structure Published (x y : Ctrl F P) (Z m : Nat) : Prop where
  hold : ∀i,i≠35 → i<Z ∨ Z+m≤i → y.index i=x.index i
  mem : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  endAt : y.index 35=Z+m

theorem Published.frame (p : Published x y Z i) : Backup.Frame x y Z (Z+i) :=
  ⟨fun j g b=>p.hold j (by unfold Backup.fixed at g;omega) b,p.mem,p.val,p.res⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem spillRun (sc : Scalars P) (u : Input F P) (a : x.index 35=Z) (lo : 49≤Z)
    (ok : ∀i∈xs,i≠35 ∧ i<49) :
    ∃y,Runs sc u (spill xs) x y (2*xs.length) ∧ Published x y Z xs.length ∧
      Raw y Z (xs.map x.index) := by
  induction xs generalizing x Z with
  | nil=>
    exact ⟨x,Runs.skip sc u x,⟨fun _ _ _=>rfl,rfl,rfl,rfl,a⟩,trivial⟩
  | cons j js ih=>
    let v := setI x Z (x.index j)
    let m := setI v 35 (v.index 35+1)
    have s : Runs sc u (block [.save 35 j,.inc 35]) x m 2 := by
      unfold m v
      rw [←a]
      exact straight sc u x _
    have pos : m.index 35=Z+1 := by
      unfold m v
      rw [set_eq,set_ne _ _ (by omega),a]
    have rest (i : Nat) (mi : i∈js) := ok i (List.mem_cons_of_mem _ mi)
    obtain ⟨y,r,p,f⟩:=ih pos (by omega) rest
    have eq : js.map m.index=js.map x.index := by
      apply List.map_congr_left
      intro i h
      have z:=rest _ h
      unfold m v
      rw [set_ne _ _ z.1,set_ne _ _ (by omega)]
    rw [eq] at f
    rw [List.length_cons,List.map_cons]
    refine ⟨y,(s.seq r).mono (by omega),⟨?_,p.mem,p.val,p.res,?_⟩,?_,f⟩
    · intro i hi d
      rw [p.hold _ hi (by omega)]
      unfold m v
      rw [set_ne _ _ hi,set_ne _ _ (by omega)]
    · rw [p.endAt];omega
    rw [p.hold _ (by omega) (by omega)]
    unfold m v
    rw [set_ne _ _ (by omega),set_eq]

theorem issueRun (sc : Scalars P) (f : Staged t u p₀ x) :
    ∃ y,Runs sc u issue x y 26 ∧ Published x y (control t u.n) 13 ∧
      Words y (control t u.n) p₀ := by
  obtain ⟨y,q,p,k⟩:=spillRun sc u (xs:=sources) f.target (Reroll.controlFloor _ _)
    (by intro i h;simp [sources] at h;omega)
  refine ⟨y,q,p,?_⟩
  simp only [sources,List.map_cons,List.map_nil,Form.Raw] at k
  exact ⟨k.1.trans f.middle,
    k.2.1.trans f.stop,
    k.2.2.1.trans f.bills,
    k.2.2.2.1.trans f.scratch,
    k.2.2.2.2.1.trans f.first,
    k.2.2.2.2.2.1.trans f.cols,
    k.2.2.2.2.2.2.1.trans f.total,
    k.2.2.2.2.2.2.2.1.trans f.axes,
    k.2.2.2.2.2.2.2.2.1.trans f.alt,
    k.2.2.2.2.2.2.2.2.2.1.trans f.tail,
    k.2.2.2.2.2.2.2.2.2.2.1.trans f.signed,
    k.2.2.2.2.2.2.2.2.2.2.2.1.trans f.cache,
    k.2.2.2.2.2.2.2.2.2.2.2.2.1.trans f.queue⟩

#print axioms issueRun

end Yard
end Trim
end PortGauge
