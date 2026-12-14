import PortArmClose
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One genuine common-root transition.  The preparation, pop,
nonzero-guarded rank insertion, double eviction and all periodic
materializations run in the identical command on either orientation
and on the source arm. No numerical mask or donor stream is supplied. -/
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

variable {old : Store F} {v' : PortPrefix.Book F P}

structure Settled (t : Table) (u : Input F P) (R : Nat) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x y : Ctrl F P) (r : Roster)
    (q : Log F P) (k : Nat) (ys : List Nat) (z₁ : Record)
    (sc : Scalars P) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (f : Frontline F P) (i j : Nat) : Prop where
  done : ∃ mid, After t u d S v s mid y r q k ys z₁ sc A rs E f i j
  frame : BatchFrame t u R x y
  owners : Owners u R y (step q f i j k)
  tags : Tags u R y (f.fuseAt i j (2*k) (2*k+1))
  complete : Complete (f.fuseAt i j (2*k) (2*k+1)) s
  value : y.value=x.value
  result : y.result=x.result

def joint (a : Recipe .rect (2*l) (4*l+1)) :=
  arrange a.tab ;;ₚ program a ;;ₚ PortArm.Donor.discharge a

def whole (a : Recipe .rect (2*l) (4*l+1)) (n m c j : Nat) :=
  arrangeFee n+(c+PortArm.Donor.fee a n m j)

variable (a : Recipe .rect (2*l) (4*l+1))
    (h : Collision a.tab u d S v s x r q k ys z₀ z₁ sc A rs E f i j)
    (arms : ReadyArms u R x q f i j) (net : Network u f.desk f.mark w)
include h arms net

theorem finishBatch (pre : BatchFrame a.tab u R x y)
    (value : y.value=x.value) (res : y.result=x.result)
    (active : After a.tab u d S v' old y z r q k ys z₁ sc A rs E f i j)
    (dir : Owners u R y (step q f i j k))
    (tag : Tags u R y (f.fuseAt i j (2*k) (2*k+1)))
    (stream : Shipment u R y f i j)
    (own : PortOwnership.Owned old (Stable f.desk f.mark)) :
    let ds := released u f i j
    ∃ b post γ, Runs sc u (PortArm.Donor.discharge a) z b
        (PortArm.Donor.fee a u.n ds.length γ) ∧ Trace (width u.n) old ds post γ ∧
      Settled a.tab u R d S (retired v' ds γ) post x b r q k ys z₁ sc A rs E f i j := by
  intro ds
  obtain ⟨post,g,tr⟩ := PortChart.Exit.Sweeper.Evict.trace (width u.n) old ds
  have shifted := active.shifted pre.arena dir tag stream
  obtain ⟨b,run,out⟩ := PortArm.Donor.dischargeRun a sc active.prepared.loaded.space
    (active.guard.keep pre.arena) active.prepared.resident.buffer shifted.2.2
    (h.addresses net) tr
  obtain ⟨final,eq,_⟩ := h.owned arms own tr
  have post' := active.retire out tr eq
  have state := post'.shifted pre.arena dir tag stream
  exact ⟨b,post,g,run,tr,⟨⟨y,post'⟩,pre.keep post'.guard,state.1,state.2.1,
    post'.complete final,post'.value.trans value,post'.result.trans res⟩⟩

variable (ar : Arena a.tab u R x) (tags : Tags u R x f)
    (owned : PortOwnership.Owned s (Stable f.desk f.mark))
include ar tags owned

theorem sourceBatch (empty : (site q f i j k).stem=none) :
    let ds := released u f i j
    ∃ z post γ, Runs sc u (joint a) x z (whole a u.n ds.length (sourceFee u.n) γ) ∧
      Trace (width u.n) s ds post γ ∧
      Settled a.tab u R d S (retired v ds γ) post x z r q k ys z₁ sc A rs E f i j := by
  intro ds
  obtain ⟨y,e,b,prep,_,v₀,r₀,_,dir,t,queue⟩ := supply h ar arms tags
  obtain ⟨u',g,mid⟩ := source a prep empty
  obtain ⟨z,post,j,run,tr,out⟩ := finishBatch a h arms net b v₀ r₀ mid dir t queue owned
  exact ⟨z,post,j,e.seq (g.seq run),tr,out⟩

theorem normalBatch (stem : (site q f i j k).stem=some p)
    (gate : x.index 25=(site q f i j k).gate) :
    let ds := released u f i j
    let op := action s q f i j k p
    ∃ z mid b post γ, Runs sc u (joint a) x z (whole a u.n ds.length (normalFee a u.n b) γ) ∧
      FiveStoreBudget.tick (width u.n) s op=some (mid,b) ∧
      Trace (width u.n) mid ds post γ ∧
      Settled a.tab u R d S (retired (append v op b) ds γ) post x z r q k ys z₁ sc A rs E f i j := by
  intro ds op
  obtain ⟨y,e,b,prep,key,v₀,r₀,bits,dir,t,queue⟩ := supply h ar arms tags
  obtain ⟨u',mid,n,g,tick,_,ready⟩ := normal a prep stem (key.trans gate) bits
  have update : PortOwnership.Owned mid (Stable f.desk f.mark) := owned.rank tick
  obtain ⟨z,post,j,run,tr,out⟩ := finishBatch a h arms net b v₀ r₀ ready dir t queue update
  exact ⟨z,mid,n,post,j,e.seq (g.seq run),tick,tr,out⟩

#print axioms finishBatch
#print axioms sourceBatch
#print axioms normalBatch
end PortClip
