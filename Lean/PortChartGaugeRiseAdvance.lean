import PortChartGaugeDropPaid

/-! One complete signed motion, from the maintained stable cap file to the new literal height, signed, and live charge tapes. Includes both contact and cap choices. -/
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

open PortSignedCap (contactTime beforeContact)
open PortShadow (Signed Moved)
open PortChart.Exit (Network Ports)
variable {δ : Lex P}

def advance (t : Table) := rearm t ;;ₚ PortShadow.advance t

structure Progress (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (s : Store F) (rr : PortRoster.Roster) (w : Books P) (a : Desk F P)
    (ms : Nat→Option Nat) (f past : Nat→Nat) (δ : Lex P) : Prop where
  ready : Ready t u R y s rr (w.tick a ms δ) (a.bump δ) ms f past
  signed : Signed u.n R y (a.bump δ) (w.tick a ms δ)
  branch : y.index 87=if beforeContact x w a ms then 1 else 0
  pointer : ∀k,w.winner a ms=some k →
    y.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k ∧
    y.index (priceAt (vault u.n R) f k+2)=k
  date : PortDeadlineMerge.key y 10=δ
  field : y.field=x.field
  result : y.result=x.result
  wide : 128≤header t
  trace : ∃z,Preserved x z R (vault u.n R) (physical u.n) w.cs.length ∧
    Stage z u.n R (vault u.n R) w a ms f past ∧ Ready t u R z s rr w a ms f past ∧
    Moved t u z y R rr w a ms δ (priceAt (vault u.n R) f)

theorem Ready.advanceRun (a : Ready t u R x s rr v₀ d₁ ms f past)
    (sc : Scalars P) (wide : 128≤header t)
    (net : Network u d₁ ms v₀) (ports : Ports d₁ ms v₀)
    (signed : Signed u.n R x d₁ v₀)
    (date : if beforeContact x v₀ d₁ ms then v₀.cap d₁ ms=some (δ+δ)
              else contactTime x=δ+δ) :
    ∃y,Runs sc u (advance t) x y (2800*physical u.n) ∧
      Progress t u R x y s rr v₀ d₁ ms f past δ := by
  obtain ⟨z,c,g,b,p⟩:=a.rearm sc wide
  have e : contactTime z=contactTime x:=by
    change (⟨z.value 10,z.value 11⟩ : Lex P)=⟨x.value 10,x.value 11⟩
    rw [g.val]
  have h : beforeContact z v₀ d₁ ms=beforeContact x v₀ d₁ ms:=by
    unfold beforeContact;rw [e]
  have pr:=a.plan.arena.above
  unfold PortFreshBank.top at pr
  have m:=PortFreshBank.before t u
  obtain ⟨pack,safe⟩:=b.bank
  obtain ⟨layout,outside⟩:=b.layout (t:=t) (u:=u) (by omega)
  obtain ⟨y,r,q,d⟩:=PortShadow.advanceRun (sc:=sc) (δ:=δ) p.plan wide pack safe layout outside
    net ports (by rw [h,e];exact date) p.tags (g.signed signed)
  rw [h] at d
  refine ⟨y,(c.seq r).mono ?_,p.moved b wide q,q.signed,d,?_,q.date,q.field.trans g.field,
    q.result.trans g.res,wide,z,g,b,p,q⟩
  · have n:=a.bank.space.nonzero
    have short:=a.bank.space.length
    unfold rearmFee;omega
  intro k h₁
  rw [←b.control.null]
  exact q.pointer _ h₁

#print axioms Ready.advanceRun

end Repair

end Files
end Yard
end Trim
end PortGauge
