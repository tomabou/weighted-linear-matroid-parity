import PortChartGaugeDropStart
import PortChartGaugeDropOrder

/-! A complete in-place active-descriptor erasure, including the registry write. No q-slot, mask, or terminal accounting information is reassigned. -/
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

namespace Remove
variable {c r₁ e b' at₁ bound delta : Nat}

def announce := block [.save 39 27]
def cmd (t : Table) := (start t ;;ₚ erase) ;;ₚ announce

structure Shrunk (x y : Ctrl F P) (R V N d c : Nat) : Prop where
  endAt : y.index (rootCell R N+1)=V+8*N+4*d+4*c
  row : ∀i,i<4*c→y.index (V+8*N+4*d+i)=x.index (V+8*N+4*d+i+4)
  keep : ∀i,i<10∨48<i→i≠rootCell R N+1→i<V+8*N+4*d∨V+8*N+4*d+4*c≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Shrunk.safe (g : Shrunk x y R V N d c) (p : 64≤N) (short : d+c<N) :
    Safe x y R V N := by
  refine ⟨?_,g.field,fun i _=>congrFun g.val i,g.res⟩
  intro i e
  have big:=Nat.mul_le_mul_left N p
  rw [Nat.mul_comm N 64] at big
  unfold spare tail at e
  exact g.keep i (by omega) (by omega) (by omega)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem finish (sc : Scalars P) (u : Input F P)
    (a : Untouched x y 10 48) (b : Cursor y R N V K B)
    (s : Shifted y z (V+8*N+4*d) (4*c))
    (p : 64≤N) (l : R+312*N≤V) :
    ∃ w,Runs sc u announce z w 1 ∧ Shrunk x w R V N d c := by
  have at₁ : z.index 39=rootCell R N+1:=(s.keep _ (by omega) (by omega)).trans b.write
  let w:=setI z (z.index 39) (z.index 27)
  have run : Runs sc u announce z w 1:=straight sc u z _
  refine ⟨w,run,?_,?_,?_,s.field.trans a.field,s.val.trans a.val,s.res.trans a.res⟩
  · unfold w;rw [at₁,set_eq,s.slot]
  · intro i e
    unfold w
    rw [at₁,set_ne _ _ (by unfold rootCell;omega),s.row _ e,a.same _ (by omega)]
  intro i h nu out
  unfold w
  rw [at₁,set_ne _ _ nu,s.keep _ (by omega) out,a.same _ h]

theorem run (sc : Scalars P) (sp : PortFreshBank.Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n)
    (reg : Registry x (physical u.n) R V v₀.cs.length)
    (space : Space R V T (physical u.n) v₀.cs.length) (h : Home x u.n R V v₀ f past)
    (point : x.index (zeroCell R (physical u.n))=priceAt V f k)
    (order : Cut v₀ k ks xs) :
    ∃ y,Runs sc u (cmd t) x y (1100*physical u.n) ∧
      Shrunk x y R V (physical u.n) ks.length xs.length := by
  have pos:=space.nonzero
  have high:=space.upper
  have short:=space.length
  have eq:=congrArg List.length order.old
  rw [List.length_reverse,List.length_append,List.length_cons] at eq
  obtain ⟨y,a,b,c⟩:=startRun sc sp ar dim reg pos point
  have spot:=order.spot h
  have new : occurs y (V+8*physical u.n) ks.length (priceAt V f k):=
    ⟨(b.same _ (by omega)).trans spot.1,fun i e=>by rw [b.same _ (by omega)];exact spot.2 i e⟩
  obtain ⟨z,m,g⟩:=eraseRun sc u (c:=xs.length) new c.first (by omega) c.target c.zero c.one
    (by rw [c.stop];omega)
  obtain ⟨w,r,v⟩:=finish sc u b c g pos high
  refine ⟨w,((a.seq m).seq r).mono ?_,v⟩
  unfold startFee locateFee readFee PortScanMeta.fee;omega

#print axioms run
#print axioms Shrunk.safe
end Remove

end Repair

end Files
end Yard
end Trim
end PortGauge
