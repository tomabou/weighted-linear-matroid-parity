import PortGrowthPaid
import PortShadowCredit
import PortChartGaugeFilePrimeRun
/-! The post-press continuation receives a concrete plan, ownership, clock
prices, and exact carried history, while retaining the original cut ledger. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable
open PortChart (Cmd Runs)
open PortChart.Exit (Books Station)
open PortChart.Exit.Sweeper hiding run
open PortChart.Exit.Sweeper.Driver (price)
open PortClip (Circuit Encounter pending noted released issued action)
open PortBill (physical lines cost)
open PortPrefix (Book Certified Extends diff spent size)
open PortPulse (Archive)
open PortPulseRetire (retired)
open PortTracked (front back)
open PortNativePC (beginAt)
open PortPivot (Bid)
open PortRoster (Roster)
open PortChart (Labels)
open RollKernel (Recipe)
open StencilPort (header)
open TensorBlocks (Table)
open BoardCalendar (Log History)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 7200

variable {F P L : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {t : Table} {f : Frontline F P} {w : Books P}
  {s : FiveStore.Store F} {v : Book F P} {archive : Archive} {q : Log F P}
  {A : L→Nat→F} {rs : List L} {E stock : List Nat} {r : PortRoster.Roster} {d : Bid} {S : Labels}
  {K i j R c deg : Nat} {x : Ctrl F P}
open PortGrowth (Filed Shift Steady)
open PortSeat (Locator Locked freshMask)
open PortGauge.Trim.Yard.Files.Repair (Registry Bounded)
open PortGauge.Trim.Yard (vault)
open PortChart.Exit.Reopen.Gauge.Stack (extend)
variable {k δ : Nat} {routes : Nat→List Nat} {y z : Ctrl F P}

structure Birth (t : Table) (u : Input F P) (R : Nat) (d : Bid) (S : Labels) (v : Book F P)
    (s : FiveStore.Store F) (x y : Ctrl F P) (r : PortRoster.Roster) (q : Log F P) (stock : List Nat)
    (archive : Archive) (sc : Scalars P) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (f : Frontline F P) (w : Books P) (i j k : Nat) (routes : Nat→List Nat) : Prop where
  prices : PortRefresh.Prices t u y (sweep (f.fuseAt i j (2*k) (2*k+1))).desk
  signed : PortShadow.Signed u.n R y (sweep (f.fuseAt i j (2*k) (2*k+1))).desk
    (w.fuse f i j (2*k) (2*k+1))
  low : PortShadow.Static u.n R x y
  moved : Shift x y u.n R k
  record : Filed y u.n R k f.desk (f.desk.indexedFork i j) w routes
  normal : f.desk.route f.mark (f.desk.indexedFork i j)=.fuse
  branch : ∃p, f.desk.s.before (f.desk.indexedFork i j)=some p
  tags : (sweep (f.fuseAt i j (2*k) (2*k+1))).mark=(f.fuseAt i j (2*k) (2*k+1)).mark
  out : SweepReturn t u R d S v s y (PortClip.painted q f i j k r) q stock
    (PortPulse.renameAt (lines u.m u.n) archive f.desk (f.desk.indexedFork i j))
    sc A rs E (sweep (f.fuseAt i j (2*k) (2*k+1))) (w.fuse f i j (2*k) (2*k+1))

theorem Birth.plan (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    PortRefresh.Plan t u R y (PortClip.painted q f i j k r) (sweep (f.fuseAt i j (2*k) (2*k+1))).desk := by
  obtain ⟨_,h,_⟩:=a.out.trace
  exact PortRefresh.initial h a.out.roles a.prices

theorem Birth.live (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    PortClip.Live t u s y := by
  obtain ⟨_,h,_⟩:=a.out.trace
  exact h.prepared.resident.buffer

theorem Birth.tagged (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    PortArm.Donor.Tagged (PortScanArena.mark u.n R) (physical u.n) y
      (sweep (f.fuseAt i j (2*k) (2*k+1))).mark := by
  obtain ⟨_,h,_⟩:=a.out.trace
  exact h.tags

theorem Birth.bounded (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    Bounded (physical u.n) (sweep (f.fuseAt i j (2*k) (2*k+1))).mark := by
  obtain ⟨_,h,_⟩:=a.out.trace
  intro i _ j m
  exact a.plan.bound _ (h.phase.base.escrow.marks i j m).1

theorem Birth.mirror (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes)
    (l : Nat) :
    let b:=(sweep (f.fuseAt i j (2*k) (2*k+1))).mark l
    b=f.mark l ∨ b=none ∨ b=some (2*k+1) := by
  obtain ⟨p,stem⟩:=a.branch
  dsimp only
  rw [a.tags]
  simp only [Frontline.fuseAt,a.normal,Desk.Response.next,stem,Option.map_some]
  split <;> first | exact .inr (.inr rfl) | split <;> simp

theorem Birth.ledger (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    w.fuse f i j (2*k) (2*k+1)=w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1) := by
  simp only [Books.fuse,a.normal,Books.respond]

theorem Birth.learned (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    Locked y u.n R (w.fuse f i j (2*k) (2*k+1)) (extend f.desk w (f.desk.indexedFork i j) routes) := by
  rw [a.ledger];exact a.record.locked

theorem Birth.mask (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes)
    (l : Nat) (lo : l<physical u.n) :
    y.index (freshMask u.n R k+l)=((w.fuse f i j (2*k) (2*k+1)).sets (Desk.spare w.cs) l).toNat := by
  rw [a.ledger];exact a.record.masks _ lo

theorem Birth.stowed (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes)
    (atx : x.index (R+55*physical u.n)=2*k) : y.index (R+55*physical u.n)=2*k := by
  have lo:=(PortGrowth.place R a.record.pair).pos
  exact (a.low _ (by omega) (by omega)).trans atx
#print axioms Birth.plan
#print axioms Birth.live
#print axioms Birth.tagged
#print axioms Birth.bounded
#print axioms Birth.mirror
#print axioms Birth.ledger
#print axioms Birth.learned
#print axioms Birth.mask
#print axioms Birth.stowed

end PortCue
