import PortChartGaugeFilePrime

/-! Populate a fresh epoch's mirror and the two permanent header words from the real tag table. Both empty and nonempty banks use this same program. -/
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

open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
def anchored (R V N i : Nat) :=
  (i<10 ∨ 49≤i) ∧ (i<rootCell R N ∨ rootCell R N+2≤i) ∧
    (i<mirror V N ∨ V+16*N≤i)

structure Baseline (x y : Ctrl F P) (R V N : Nat) : Prop where
  keep : ∀ i,anchored R V N i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def commit (t : Table) := (prime t ;;ₚ build) ;;ₚ push 45 [44,46]
def commitFee (n : Nat) := primeFee n+(physical n*(4*physical n+14)+1)+4

def Bounded (N : Nat) (ms : Nat→Option Nat) := ∀ i,i<N → ∀ j,ms i=some j → j<N

theorem taggedValid (h : Tagged T N x ms) (b : Bounded N ms) (hi : i<N) :
    x.index (PortArm.Donor.bank T N+i)≤N := by
  rw [h _ hi]
  cases m : ms i with
  | none => exact Nat.zero_le _
  | some j=>exact b i hi j m

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem commitRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n)
    (stop : x.index 26=vault u.n R+8*physical u.n+4*d) (short : d≤physical u.n)
    (tags : Tagged (PortScanArena.mark u.n R) (physical u.n) x ms)
    (sm : Bounded (physical u.n) ms) :
    ∃ y,Runs sc u (commit t) x y (commitFee u.n) ∧
      Baseline x y R (vault u.n R) (physical u.n) ∧
      Registry y (physical u.n) R (vault u.n R) d ∧
      Mirror y (physical u.n) (PortRole.bank u.n R) (vault u.n R) ms := by
  have hn:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have z:=space hn short R
  have hi:=z.upper
  have s:=z.nonzero
  obtain ⟨v,p,f,r⟩:=primeRun sc sp ar dim inner stop
  have addr : R+264*physical u.n=PortArm.Donor.bank (PortScanArena.mark u.n R) (physical u.n) :=
    by unfold PortArm.Donor.bank PortScanArena.mark;omega
  have small (i : Nat) (e : i<physical u.n) : v.index (R+264*physical u.n+i)≤physical u.n := by
    rw [f.same _ (by omega),addr];exact taggedValid tags sm e
  obtain ⟨m,q,g⟩:=buildRun sc u r.tag r.zero r.role r.left r.right r.stop (by omega)
    (by unfold mirror;omega) (by unfold mirror auxBase;omega) small
  have reg (i : Nat) (l : 44≤i) (h : i≤46) : m.index i=v.index i :=
    g.keep _ (by unfold cold;omega) (by unfold mirror;omega) (by unfold auxBase;omega)
  have dst : m.index 45=rootCell R (physical u.n):=(reg _ (by decide) (by decide)).trans r.target
  obtain ⟨y,a,e⟩:=pushRun sc u [44,46] (by unfold rootCell;omega)
    (by decide) (by simp) dst
  have keep (i : Nat) (h : 49≤i) (l : rootCell R (physical u.n)+2≤i) : y.index i=m.index i :=
    e.keep _ (by omega) (.inr l)
  have fee : 2*[44,46].length=4:=rfl
  rw [show 2*([44,46] : List Nat).length=4 from fee] at a
  refine ⟨y,(p.seq q).seq a,⟨?_,e.field.trans (g.field.trans f.field),
    e.val.trans (g.val.trans f.val),e.res.trans (g.res.trans f.res)⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro i ⟨a,b,c⟩
    unfold mirror at c
    rw [e.keep _ (by omega) b,g.keep _ (by unfold cold;omega) (by unfold mirror;omega)
      (by unfold auxBase;omega),f.same _ (by omega)]
  · exact e.data.1.trans ((reg _ (by decide) (by decide)).trans r.base)
  · exact e.data.2.1.trans ((reg _ (by decide) (by decide)).trans r.endAt)
  · intro i l
    rw [keep _ (by unfold mirror;omega) (by unfold rootCell mirror;omega),g.data _ l,
      f.same _ (by omega),addr,tags _ l,code]
    rfl
  intro i l
  rw [keep _ (by unfold auxBase;omega) (by unfold rootCell auxBase;omega),g.addr _ l]

#print axioms commitRun

end Repair

end Files
end Yard
end Trim
end PortGauge
