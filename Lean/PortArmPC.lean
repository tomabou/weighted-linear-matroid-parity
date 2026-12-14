import PortArmPrice
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Fixed site and return address for the combined creator and
retirement loop. A genuinely edit-free source takes a linear Segment;
it is not a spurious paid transcript transition. -/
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

def installed (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd) (left : Program)
    (done : Nat) (right : Program) := install a price left (joint a) done right

variable (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (h : Collision a.tab u d S v s x r q k ys z₀ z₁ sc A rs E f i j)
    (arms : ReadyArms u R x q f i j) (net : Network u f.desk f.mark w)
    (ar : Arena a.tab u R x) (tags : Tags u R x f)
    (owned : PortOwnership.Owned s (Stable f.desk f.mark))
    (renew : Renew u v z₀ z₁) (hn : 0<u.n) (pc : x.pc=beginAt a price left)
    (room : edge z₀+(released u f i j).length≤edge z₁)
include h arms net ar tags owned renew hn pc

theorem plainSite (empty : (site q f i j k).stem=none)
    (nil : released u f i j=[]) :
    ∃ y m, Segment (PortController.step
      (body a price reject ret (installed a price left done right) gap tail) sc u) x y m ∧
      m≤2400*physical u.n ∧ y.pc=done ∧ Linked u v z₁ ∧
      Settled a.tab u R d S v s x y r q k ys z₁ sc A rs E f i j := by
  obtain ⟨y,post,γ,g,tr,out⟩ := sourceBatch a h arms net ar tags owned empty
  rw [nil] at tr g out
  cases tr
  rw [PortPulseRetire.stop] at out
  obtain ⟨m,e,cap⟩ := segment a price reject ret done left right gap tail g pc
  refine ⟨_,m,e,?_,rfl,renew.source h.valid h.actual h.same,out.returned done⟩
  have boot := PortArmPay.startup hn
  have rest := PortClipCharge.linear hn
  simp only [whole,PortArm.Donor.fee,PortChart.Exit.Sweeper.Evict.calls,List.length_nil,
    Nat.zero_mul] at cap
  omega

include room

theorem sourceSite (empty : (site q f i j k).stem=none)
    (many : released u f i j≠[]) (hc : PortArmPay.minimum a≤c) (deg : Nat) :
    let ds := released u f i j
    ∃ post γ, let next := retired v ds γ
      Trace (width u.n) s ds post γ ∧ Linked u next z₁ ∧ size v<size next ∧
      PortNative.Step a ret (front a price reject (installed a price left done right))
        (back a price reject ret (installed a price left done right) gap tail)
        sc u c deg v next (diff (spent u.n next) (spent u.n v)) x
        (fun y=>y.pc=done ∧ Settled a.tab u R d S next post x y r q k ys z₁ sc A rs E f i j) := by
  intro ds
  obtain ⟨y,post,γ,g,tr,out⟩ := sourceBatch a h arms net ar tags owned empty
  obtain ⟨m,e,cap⟩ := segment a price reject ret done left right gap tail g pc
  have route := PortPulseRetire.source renew h.valid h.actual h.same
  obtain ⟨link,_,cert,_⟩ := route.close room h.start.resident.old tr
  have ext := PortPulseRetire.growth v ds γ
  have pos : 0<ds.length := List.length_pos_iff.mpr many
  have pay := sourceCredit (v:=v) (γ:=γ) a hn hc deg many (Or.inl rfl)
  exact ⟨post,γ,tr,link,by rw [ext.2];omega,.embedded cert ext.1 e
    (Nat.le_trans cap pay) ⟨rfl,out.returned done⟩⟩

theorem normalSite (stem : (site q f i j k).stem=some p)
    (gate : x.index 25=(site q f i j k).gate)
    (hc : PortArmPay.minimum a≤c) (deg : Nat) :
    let ds := released u f i j
    let op := action s q f i j k p
    ∃ mid b post γ, let next := retired (append v op b) ds γ
      FiveStoreBudget.tick (width u.n) s op=some (mid,b) ∧
      Trace (width u.n) mid ds post γ ∧ Linked u next z₁ ∧ size v<size next ∧
      PortNative.Step a ret (front a price reject (installed a price left done right))
        (back a price reject ret (installed a price left done right) gap tail)
        sc u c deg v next (diff (spent u.n next) (spent u.n v)) x
        (fun y=>y.pc=done ∧ Settled a.tab u R d S next post x y r q k ys z₁ sc A rs E f i j) := by
  intro ds op
  obtain ⟨y,mid,b,post,γ,g,tick,tr,out⟩ := normalBatch a h arms net ar tags owned stem gate
  obtain ⟨m,e,cap⟩ := segment a price reject ret done left right gap tail g pc
  have one : FiveStoreBudget.credit op=1 := rfl
  have route := PortPulseRetire.normal renew h.valid h.actual h.same one b
  have held := (receipt h.start.resident.old tick).2
  obtain ⟨link,_,cert,_⟩ := route.close room held tr
  have ext := composite v op ds b γ
  have up : PortArmPay.minimum a≤total a c := by unfold total;omega
  have pay := PortArmPay.normal (v:=v) (ds:=ds) (j:=γ) (b:=b) a hn up deg one (Or.inl rfl)
  exact ⟨mid,b,post,γ,tick,tr,link,ext.2,.embedded cert ext.1 e
    (Nat.le_trans cap pay) ⟨rfl,out.returned done⟩⟩

#print axioms plainSite
#print axioms sourceSite
#print axioms normalSite
end PortClip
