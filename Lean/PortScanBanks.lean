import PortScanProtected
import PortRecordLaunch

/-! From the actual relocated chart and the blank log to four simultaneous
capped-search banks. The cap itself is applied by each subsequent lane.
All bank construction and setup is paid with sixteen packet units per
physical label. No pre-sorted or pre-initialized memory is assumed. -/
namespace PortScanRecovered
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical lines)
open PortFreshBank (top base cap Space before Loaded Meter Session)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open TensorBlocks (Table)
open FiveBound (width)
open PortPivot (phase2 Bid)
open PortRoster (Roster Layout Encoded)
open PortPrefix (Book)
open PortWalkPath (Prepared)
open PortRawPath (Resident)
open PortLedger (Record)
open BoardCalendar (Log)
open PortFreshPairs (queue)
open RollKernel (Recipe)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {i j p n w N R : Nat} {s : FiveStore.Store F} {d : Bid} {L : Labels}
    {v : Book F P} {e : Record} {q : Log F P} {r : Roster} {xs B C : List Nat}

open PortScanArena (Arena order Protected)
open PortRecordStart (Exterior output roles Banks)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortLaunch.Records (Item ptr)
open PortLaunch (desk)

def banks (t : Table) := PortScanSetup.cmd t ;;ₚ PortRecordStart.cmd t

theorem fare (t : Table) (hn : 0<n) :
    PortScanSetup.fee (physical n)+13*physical n*packet t n ≤
    16*physical n*packet t n := by
  have low := Nat.mul_le_mul_left (physical n) (show 68≤packet t n by unfold packet;omega)
  have N : 64≤physical n := by unfold physical;omega
  rw [Nat.mul_assoc 13,Nat.mul_assoc 16]
  unfold PortScanSetup.fee
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}

theorem View.sorted {h : PortRosterBootPC.Ready t price D x}
    (v : View h y) (wide : 128≤header t) (ar : Arena t D.u R y)
    (f : Exterior t D.u R y z) : View h z := by
  have g := Protected.ofExterior wide f
  refine ⟨g.prepared ar v.first,g.prepared ar v.charged,g.session ar v.armed,
    v.zero,v.vacant,g.signed ar v.signed,?_⟩
  intro i hi
  obtain ⟨l,r,p,q,w⟩ := v.items i hi
  have d := order t D.u
  have lim := ar.above
  let a := ptr (PortLaunch.Records.base t D) i
  have lo : queueBase t D.u+physical D.u.n≤a := Nat.le_add_right _ _
  have size : D.N=physical D.u.n := rfl
  have topBound : a+1<R := by unfold PortLaunch.Records.base at r; unfold a PortLaunch.Records.base;omega
  have low : 100≤a := l
  have ok (j : Nat) (left : a≤j) (right : j≤a+1) : z.index j=y.index j :=
    f.keep j (by omega) (.inr (by unfold roles;unfold physical at lo;omega)) (.inl (by omega))
  refine ⟨l,r,(ok a (by omega) (by omega)).trans p,
      (ok (a+1) (by omega) (by omega)).trans q,?_⟩
  change (⟨z.value a,z.value (a+1)⟩ : ParityPrice.Lex P)=_
  rw [f.vals a (.inl (by omega)),f.vals (a+1) (.inl topBound)]
  exact w

structure Ready (prior : PortRosterBootPC.Ready t price D x) (y : Ctrl F P) (trees : Trees) :
    Prop where
  arena : Arena t D.u (x.index 2) y
  chart : View prior y
  heap : Banks y D.u.n (x.index 2) (PortLaunch.Records.base t D)
    prior.toSorted.sample.shot.task trees
  first : y.index 27=output t D.u
  last : y.index 30≤roles t D.u

theorem run (h : PortScanBoot.Ready a price D z) (wide : 128≤header a.tab) :
    ∃ (x y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D x) (trees : Trees),
      Runs D.sc D.u (banks a.tab) z y (16*D.N*packet a.tab D.u.n) ∧ Ready prior y trees := by
  obtain ⟨x,w,prior,g,reload,ar,place,v⟩ := launch h wide
  obtain ⟨y,trees,c,f,data,first,last⟩ := PortRecordStart.run prior.toLoaded reload
  rw [place] at f data
  exact ⟨x,y,prior,trees,(g.seq c).mono (fare _ D.positive),
    (Protected.ofExterior wide f).arena ar,v.sorted wide ar f,data,first,last⟩

#print axioms fare
#print axioms View.sorted
#print axioms run
end PortScanRecovered

