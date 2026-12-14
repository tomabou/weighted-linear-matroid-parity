import PortArmAdvance
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Physical clip, rank and donor release from the ordinary post-probe
state. The opened phase excludes unowned source clips, so the actual
rank ticket also pays *every* word of predecessor and arm generation. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open PortArm.Donor (Stage Tagged Parcel)
open PortChart.Exit.Sweeper (Complete)
open PortChart.Exit.Sweeper.Evict (roster Trace Stable paired observed)
open PortChart.Exit (Network Books)
open ForestLine.Executable.Desk (Response)
open PortScanArena (location)
open StencilPort (header)
open PortPulseRetire (retired)
variable {ds : List Nat} {post : Store F} {w : Books P} {γ : Nat}

open PortPrefix (size spent diff Extends)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)
open PortDispatchSteps (total)
open PortController (step)
open PortPulseRetire (edge)
variable {reject ret done c deg : Nat} {left right gap tail : Program} {price : Cmd}
open PortPulse (Archive Names waiting book renameAt)
open PortChart.Exit (OpenPhase)
open PortChart.Exit.Sweeper (Clear)
variable {archive : Archive}

def press (a : Recipe .rect (2*l) (4*l+1)) := opening a.tab ;;ₚ joint a

abbrev booked (v : PortPrefix.Book F P) (s : Store F) (q : Log F P) (f : Frontline F P)
    (i j k p b : Nat) (ds : List Nat) (γ : Nat) := retired (append v (action s q f i j k p) b) ds γ

abbrev Pressed (t : Table) (u : Input F P) (R : Nat) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x y : Ctrl F P) (r : Roster)
    (q : Log F P) (k : Nat) (ys : List Nat) (archive : Archive)
    (sc : Scalars P) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (f : Frontline F P) (w : Books P) (i j : Nat) :=
  let z := f.fuseAt i j (2*k) (2*k+1)
  let note := renameAt (lines u.m u.n) archive f.desk (f.desk.indexedFork i j)
  Settled t u R d S v s x y r q k ys (issued u archive f i j) sc A rs E f i j ∧
  Linked u v (issued u archive f i j) ∧ OpenPhase sc u z (w.fuse f i j (2*k) (2*k+1)) ∧
    Names (lines u.m u.n) z note

omit [LT P] [DecidableEq P] [Std.LawfulOrderLT P] in
theorem pressPaid {b : Nat} {op : FiveStore.Op F} {bill : PhaseMachine.Bill}
    (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<u.n) (hc : PortArmPay.minimum a≤c)
    (deg : Nat) (one : FiveStoreBudget.credit op=1)
    (invoice : PortRankLedger.Billed u.n v (retired (append v op b) ds γ) bill) :
    openFee u.n+whole a u.n ds.length (normalFee a u.n b) γ+1 ≤
      PortBill.cost bill (PortResidual.tariff a c deg u.n) := by
  have main := PortArmPay.normal a hn hc deg one invoice
  have part := PortArmPay.costPart (PortArmPay.due invoice one) u.n
    (StencilRepeat.fee a (physical u.n)) c deg
  have d : 2400≤c := by unfold PortArmPay.minimum at hc;omega
  have w := Nat.le_mul_of_pos_right (physical u.n) (FiveBound.width_pos hn)
  have h : 2400*physical u.n ≤ PortBill.cost bill
      (PortFuel.prices u.n c deg (StencilRepeat.fee a (physical u.n))) :=
    Nat.le_trans (Nat.le_trans (Nat.mul_le_mul d
      (show physical u.n≤physical u.n*width u.n+b*((physical u.n)^2+StencilRepeat.fee a (physical u.n))
        by omega)) (Nat.le_add_right _ _)) part
  rw [PortResidual.tariff,PortDispatchSteps.split]
  unfold PortDispatchLedger.kernel
  have e : openFee u.n≤2400*physical u.n := by unfold openFee physical;omega
  omega

theorem Encounter.run (a : Recipe .rect (2*l) (4*l+1))
    (h : Encounter a.tab u R d S v s x r q xs archive sc A rs E f w i j) :
    let ds := released u f i j
    ∃ k ys p mid b post γ y, let op := action s q f i j k p
      let next := retired (append v op b) ds γ
      xs=k::ys ∧ (site q f i j k).stem=some p ∧
      Runs sc u (press a) x y (openFee u.n+whole a u.n ds.length (normalFee a u.n b) γ) ∧
      FiveStoreBudget.tick (width u.n) s op=some (mid,b) ∧
      Trace (width u.n) mid ds post γ ∧ PortPrefix.Certified u.m u.n next ∧
      Pressed a.tab u R d S next post x y r q k ys archive sc A rs E f w i j := by
  intro ds
  obtain ⟨k,ys,beg,stock,open',safe',p₀⟩ := h.openRun
  obtain ⟨p,stem⟩ := h.inherited k
  obtain ⟨y,mid,b,post,γ,g,tick,tr,out⟩ := normalBatch a p₀.collision p₀.arms p₀.net
    p₀.arena p₀.tags p₀.own stem p₀.gate
  let op := action s q f i j k p
  have one : FiveStoreBudget.credit op=1 := rfl
  have col := p₀.collision
  have route := PortPulseRetire.normal p₀.renew col.valid col.actual col.same one b
  have held := (receipt col.start.resident.old tick).2
  obtain ⟨link,_,cert,_⟩ := route.close p₀.room held tr
  exact ⟨k,ys,p,mid,b,post,γ,y,stock,stem,open'.seq g,tick,tr,cert,out.prepend h.arena safe',
    link,h.advance stock⟩

#print axioms pressPaid
#print axioms Encounter.run
end PortClip
