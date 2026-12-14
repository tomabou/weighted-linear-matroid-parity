import PortStripsPost
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}
open ForestLine.Executable (Shelf Clip)
open PortChart.Exit.Sweeper (scan probe sweep order)
open PortRoster (edit)
open PortRoster.Stem (active)
open PortRoster.Roles (Notice leftClass rightClass)
open PortClip (painted site)
variable {next old : Desk F P}
open PortCue (SweepReturn)
open PortPulse (renameAt)
open PortScanRecovered (roster labels)
open RollKernel (Recipe)
variable {K : Nat}
open PortClip (roots rootsFee Tested)
open PortCue (sweptBook)
open PortPulseRetire (retired)
open PortClip (released)
variable {o : FiveStore.Op F} {out : Store F} {γ ι : Nat}
open PortBill (cost)
open PortResidual (tariff)
open PortController (step join)
open PortTracked (body front back)
open PortNativePC (beginAt codeSite)
open PortScanBoot (middle)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
variable {fuel deg reject ret cross : Nat} {left right gap tail : Program}

def resume (t : Table) := mount t ;;ₚ drive t ;;ₚ roots t

def resumeFee (t : Table) (D : Job F P) (v z : PortPrefix.Book F P) :=
  554*D.N+121+(charge t D v z+rootsFee D.u.n)

def startFee (D : Job F P) := 220*D.N+67

structure Reach (t : Table) (D : Job F P) (R : Nat) (d : Bid) (S : Labels)
    (s : Store F) (x : Ctrl F P) (r : Roster) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (c : Cycle F P) (v : PortPrefix.Book F P) (i j : Nat) : Prop where
  node : Node t D R d S s x r A rs E c i j
  flag : PortChart.test x (.le 18 11) ↔ c.desk.ancestorAt i≠c.desk.ancestorAt j
  cert : Certified D.u.m D.u.n c.ledger
  grows : Extends v c.ledger
  size : PortPrefix.size v<PortPrefix.size c.ledger
  whole : amount D v+D.N≤amount D c.ledger
  edits : c.ledger.log.edits=v.log.edits
  queries : c.ledger.log.queries=v.log.queries

theorem Node.resume (h : Node t D R d S s x r A rs E c i j)
    (wide : 128≤header t) (same : c.desk.ancestorAt i=c.desk.ancestorAt j)
    (held : x.index (scratch D.u.n R)=2*k)
    (charge : Prices t D.u y (rolled c i j k).desk)
    (sign : Signed D.u.n R y (rolled c i j k).desk (tagged c i j k))
    (fixed : Static D.u.n R x y)
    (paid : SweepReturn t D.u R d S v out y (marked c i j k r) c.log ys
      (branchAt D.u c i j) D.sc A rs E (rolled c i j k) (tagged c i j k))
    (old : c.ledger.log.outer=v.log.outer) :
    ∃ z b i' j',Runs D.sc D.u (PortStrips.resume t) y z (resumeFee t D v b.ledger) ∧
      Reach t D R d S out z (marked c i j k r) A rs E b v i' j' := by
  obtain ⟨u,l,h₁,e,_⟩ := h.follow wide same held charge sign fixed paid old
  obtain ⟨z,b,i',j',h₂,fin⟩ := driveRun wide e
  obtain ⟨g,h₃,w,flag⟩ := fin.test wide
  exact ⟨g,b,i',j',h₁.seq (h₂.seq h₃),w,flag,fin.valid,fin.grows,fin.size,fin.whole,fin.edits,fin.queries⟩

def minimum (a : Recipe .rect (2*K) (4*K+1)) :=
  max (PortCue.minimum a) (PortScanTariff.price a.tab 1060)

def debit (a : Recipe .rect (2*K) (4*K+1)) (D : Job F P) (fuel deg : Nat) (v b : PortPrefix.Book F P) :=
  cost (diff (spent D.u.n b) (spent D.u.n v)) (tariff a fuel deg D.u.n)

theorem Reach.pay (a : Recipe .rect (2*K) (4*K+1))
    (h : Reach a.tab D R d S s x r A rs E c v i j) (ok : minimum a≤fuel) (deg : Nat) :
    startFee D+1+(resumeFee a.tab D v c.ledger+2) ≤ debit a D fuel deg v c.ledger := by
  let q := diff (spent D.u.n c.ledger) (spent D.u.n v)
  have cap : PortScanTariff.price a.tab 1060≤total a fuel :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) ok) (by unfold total;omega)
  have bound := PortScanTariff.pay a.tab D.positive cap deg (kernel a D.u.n) q (Nat.le_refl _)
  have links := h.whole
  let L := amount D c.ledger-amount D v
  have many : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have low := Nat.mul_le_mul (show D.N≤L by unfold L;omega)
    (show 68≤packet a.tab D.u.n by unfold packet;omega)
  refine Nat.le_trans ?_ bound
  change 220*D.N+67+1+(554*D.N+121+(1040*L*packet a.tab D.u.n+(470*D.N+103))+2)≤
    1060*L*packet a.tab D.u.n+q.index
  rw [Nat.mul_assoc 1040,Nat.mul_assoc 1060]
  omega

theorem debitAdd (a : Recipe .rect (2*K) (4*K+1)) (D : Job F P) (fuel deg : Nat)
    (cert₀ : Certified D.u.m D.u.n prev) (cert₁ : Certified D.u.m D.u.n cur)
    (cert₂ : Certified D.u.m D.u.n later) (e₀ : Extends prev cur) (e₁ : Extends cur later) :
    debit a D fuel deg prev cur+debit a D fuel deg cur later ≤ debit a D fuel deg prev later := by
  have h := (PortPrefix.progress D.positive cert₀ cert₁ e₀).1
  have m := (PortPrefix.progress D.positive cert₁ cert₂ e₁).1
  have e := PortResidual.monotone (PortPrefix.carry h m) (tariff a fuel deg D.u.n)
  rw [PortMicro.additive] at e
  exact e

#print axioms Node.resume
#print axioms Reach.pay
#print axioms debitAdd
end PortStrips
