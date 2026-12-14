import PortChartSignedCapFile

/-! Read the actual negative-charge deadline and choose the guarded
instruction branch once before heap construction. Presence is encoded
in integer registers; no formal parameter supplies it. -/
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

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

variable {δ : Lex P}


open PortChart.Cutoff (Preloaded)
open PortChart.Exit (Network)
open PortSignedCap (clockRead signedCap)

def copyLimit : List Atom :=
  [.subW (.reg 15) (.reg 8) (.reg 8),.addW (.reg 16) (.reg 8) (.reg 15),
    .addW (.reg 17) (.reg 9) (.reg 15),.lit 79 0]

def preload (t : Table) := rearm t ;;ₚ (signedCap ;;ₚ block copyLimit)

structure Loaded (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (s : Store F) (rr : PortRoster.Roster) (w : Books P) (a : Desk F P)
    (ms : Nat→Option Nat) (f past : Nat→Nat) : Prop where
  ready : Ready t u R y s rr w a ms f past
  pre : Preloaded y (w.cap a ms)
  branch : test y (.le 78 79) ↔ w.cap a ms=none
  wide : 128≤header t
  trace : ∃z,Preserved x z R (vault u.n R) (physical u.n) w.cs.length ∧ Seen z y R (physical u.n)

theorem copyNames :
    Preloaded (after sc x copyLimit) (clockRead x) ∧
    (test (after sc x copyLimit) (.le 78 79) ↔ clockRead x=none) := by
  constructor
  · intro h e
    unfold clockRead at e
    split at e
    · contradiction
    have bind:PriceBank.read x (PriceBank.regs 8)=h:=Option.some.inj e
    rw [←bind]
    change (⟨x.value 8+(x.value 8-x.value 8),x.value 9+(x.value 8-x.value 8)⟩:Lex P)=⟨x.value 8,x.value 9⟩
    simp;grind
  change x.index 78≤0 ↔ _
  simp [clockRead]

theorem copyRetain (i : Nat) (lo : 18≤i) : (after sc x copyLimit).value i=x.value i := by
  simp only [copyLimit,after,act,setV,setI,Adr.atReg,put]
  repeat first | split | omega | rfl

theorem Ready.preloadRun (a : Ready t u R x s rr v₀ d₁ ms f past)
    (sc : Scalars P) (wide : 128≤header t) (net : Network u d₁ ms v₀) :
    ∃y,Runs sc u (preload t) x y (1800*physical u.n) ∧
      Loaded t u R x y s rr v₀ d₁ ms f past := by
  obtain ⟨z,r,e,b,p⟩:=a.rearm sc wide
  obtain ⟨m,k,clock,_,_,keep,values,field,res⟩:=PortSignedCap.signedCapRun (sc:=sc) b.bank.1 net
  let y:=after sc m copyLimit
  have tail : Runs sc u (block copyLimit) m y 4:=straight _ _ _ _
  have hold : Seen z y R (physical u.n) := by
    refine ⟨?_,fun i lo=>(copyRetain _ lo).trans (values i (by omega) (by omega)),field,res⟩
    intro i lo bound
    have h : y.index i=m.index i:=set_ne _ _ (by omega)
    have short:=b.space.length
    refine h.trans (keep _ ⟨by omega,?_,?_⟩)
    · rw [b.control.null];unfold zeroCell;omega
    rw [b.control.dst,b.control.last];unfold out;omega
  obtain ⟨memory,tag⟩ := copyNames (sc:=sc) (x:=m)
  rw [clock] at memory tag
  refine ⟨y,(r.seq (k.seq tail)).mono ?_,p.returned wide hold,memory,tag,wide,z,e,hold⟩
  have := b.space.length
  have := b.space.nonzero
  unfold rearmFee
  omega

#print axioms copyNames
#print axioms copyRetain
#print axioms Ready.preloadRun
end Repair
end Files
end Yard
end Trim
end PortGauge
