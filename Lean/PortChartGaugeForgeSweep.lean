import PortChartGaugeForgeConvert

/-! A single donor cursor sweep converts every provisional raw mark into its final absolute role pointer, including arbitrary simultaneous child activations. No restart per donor. -/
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

def Work (T N i : Nat) := ∃j,j<N ∧ i=owner T N j

structure Round (x y : Ctrl F P) (T N U i : Nat) (ms : Nat→Option Nat) : Prop where
  start : y.index 30=slot T i
  cursor : y.index 31=i+1
  addr : y.index 32=U+i
  finish : y.index 33=N+1
  nowAt : ∀j,j<N→y.index (owner T N j)=now U i (ms j)
  keep : ∀j,live j→¬Work T N j→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Donors (T N U : Nat) (func : Nat→Nat) (ms : Nat→Option Nat) : Prop where
  low : 49≤T
  base : N<U
  anchors : ∀j i,ms j=some i→func i=j
  bounded : Bounded N ms

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem sweepRun (sc : Scalars P) (u : Input F P)
    (h : Donors T N U func ms) (g : Slots T N x func)
    (a : x.index 30=T) (b : x.index 31=1) (p : x.index 32=U)
    (e : x.index 33=N+1)
    (r : ∀j,j<N→x.index (owner T N j)=encode (ms j)) :
    ∃y,Runs sc u rounds x y (N*12+1) ∧ Round x y T N U N ms := by
  have lo:=h.low
  apply iterate (n:=N) (k:=10) (d:=.le 33 31) (body:=run)
    (fun i y=>Round x y T N U i ms)
  · exact ⟨a,b,p,e,fun j l=>(r _ l).trans (initial _ _).symm,fun _ _ _=>rfl,rfl,rfl,rfl⟩
  · intro i hi z t
    refine ⟨by rw [test,t.finish,t.cursor];omega,?_⟩
    have bi:=g.bounded i hi
    have at₁ : z.index (z.index 30)=owner T N (func i):=by
      rw [t.start,t.keep _ (by unfold live slot;omega)
        (by unfold Work slot owner;omega),g.addr _ hi]
    obtain ⟨y,c,s⟩:=runStep sc u at₁ (by unfold owner;omega)
    refine ⟨y,c,⟨by rw [s.next,t.start];unfold slot;omega,
      by rw [s.axis,t.cursor],by rw [s.addr,t.addr];omega,s.stop.trans t.finish,?_,?_,
      s.field.trans t.field,s.val.trans t.val,s.res.trans t.res⟩⟩
    · intro j hj
      by_cases eq : func i=j
      · subst j
        rw [s.word,t.cursor,t.nowAt _ bi,t.addr,progress _ hi h.base]
      rw [s.keep _ (by unfold live owner;omega) (by unfold owner;omega),t.nowAt _ hj]
      exact (skipped eq h.anchors).symm
    intro j l outside
    exact (s.keep j l (fun eq=>outside ⟨func i,bi,eq⟩)).trans (t.keep j l outside)
  intro y t
  rw [test,t.finish,t.cursor];omega

#print axioms sweepRun
end Forge

end Repair

end Files
end Yard
end Trim
end PortGauge
