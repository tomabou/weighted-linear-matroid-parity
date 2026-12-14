import PortChartRecutRank
import PortArmClose
/-! A physical charge is recorded once per actual marked donor, not per
integer chosen for an old or a reused key. -/
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}

open PortRoster (Roster Encoded Shows)
open PortFreshBank (Space Stored)
open PortScanArena (Masked Protected Guard)
open PortArm.Donor (Tagged Parcel)
open PortClip (BatchFrame)
open ForestLine.Executable.Desk (Response)
variable {rr:Roster} {K:Nat} {A : Recipe .rect (2*K) (4*K+1)}

open PortChart.Exit.Sweeper (Match)
open PortChart.Exit.Sweeper.Evict (Stable Trace)
open PortClipVacant (Zero)
open PortOwnership (Owned)
open PortScanArena (location)
open PortRoster.Stem (encode)
open PortClip (program normalFee)
open PortArm.Donor (discharge dischargeRun fee)

theorem used.owned (h:used N a d c k s s₁ r) (v:Owned s (Stable a ms)) :
    Owned s₁ (Stable a ms) := by
  rcases h with ⟨_,rfl,_⟩|⟨_,_,act⟩
  · exact v
  exact v.rank act

structure Shipment (u:Input F P) (R:Nat) (x:Ctrl F P) (d:Desk F P)
    (ds:Nat→Option Nat) (c:Cutout) (k:Nat) : Prop where
  dir:Directory (mark u.n R) (physical u.n) x (d.s.fold c (2*k) (2*k+1))
  tags:Tagged (mark u.n R) (physical u.n) x (Response.fuse.next d c (2*k+1) ds)
  cargo:Parcel (mark u.n R) (physical u.n) (observed d ds c (physical u.n)) x

theorem Shipment.pass (v:Shipment u R x d ds c k) (ar:Arena t u R x)
    (hn:0<physical u.n) (g:Guard t u x y) : Shipment u R y d ds c k := by
  have same:=g.stays ar
  have :=location u.n R
  refine ⟨v.dir.stays same,?_,v.cargo.copy ?_⟩
  · intro j h
    exact (same _ (by unfold PortArm.Donor.bank;omega)
      (by unfold PortArm.Donor.bank;omega)).trans (v.tags j h)
  intro i a b
  unfold PortArm.Donor.head at a
  unfold PortArm.Donor.last at b
  exact same _ (by omega) (by omega)

def install (A:Recipe .rect (2*K) (4*K+1)) := program A ;;ₚ discharge A

def budget (A:Recipe .rect (2*K) (4*K+1)) (n m r q:Nat) :=
  normalFee A n r+fee A n m q

structure Issued (t:Table) (u:Input F P) (R:Nat) (a d:Desk F P) (ms ds:Nat→Option Nat)
    (c:Cutout) (k:Nat) (x y:Ctrl F P) (s s₁ s₂:Store F) (rr:Roster) (xs:List Nat) (r q:Nat) :
    Prop where
  base:Base t u R y s₂ (placed rr a d c k) xs
  shows:Shows (physical u.n) (placed rr a d c k) false
    (a.clip c (2*k) (2*k+1)).shelf.rows (a.clip c (2*k) (2*k+1)).shelf.cols
  guard:Guard t u x y
  pre:Prefix t u x y
  shipment:Shipment u R y d ds c k
  act:used u.n a d c k s s₁ r
  trace:Trace (width u.n) s₁ (observed d ds c (physical u.n)) s₂ q
  real:Match (a.clip c (2*k) (2*k+1)) s₂
  stable:Owned s₂ (Stable (a.clip c (2*k) (2*k+1)) (Response.fuse.next a c (2*k+1) ms))
  vac:Zero (eval s₂) xs
  reset:q*width u.n+FiveStore.width s₂≤FiveStore.width s₁+2*(c.keys a.s.g.block).length
  bits:∀i,i<physical u.n→y.index (queueBase t u+i)=x.index (queueBase t u+i)

theorem Bundle.installRun (o:Bundle a d ms ds b i j c)
    (A:Recipe .rect (2*K) (4*K+1)) (sc:Scalars P)
    (v:Base A.tab u R x s rr (k::xs))
    (all:Shows (physical u.n) rr false a.shelf.rows a.shelf.cols)
    (ps:a.shelf.Sparse) (links:a.s.Links a.shelf.M)
    (fit:∀i∈a.shelf.axes,i<physical u.n)
    (fresh:a.shelf.Fresh (a.tag c (2*k) (2*k+1))) (small:2*k+1<physical u.n)
    (arg:x.index 24=encode (d.s.before c)) (gate:x.index 25=d.s.mouth c)
    (bits:PortClip.mask A.tab u (d.tag c (2*k) (2*k+1)).inside x)
    (old:Match a s) (vac:Zero (eval s) (k::xs)) (nd:(k::xs).Nodup)
    (plan:a.s.Plan c (2*k) (2*k+1)) (owned:Owned s (Stable a ms))
    (stream:Shipment u R x d ds c k) :
    ∃y s₁ s₂ r q,Runs sc u (install A) x y
      (budget A u.n (observed d ds c (physical u.n)).length r q) ∧
      Issued A.tab u R a d ms ds c k x y s s₁ s₂ rr xs r q := by
  obtain ⟨m,s₁,r,first,h⟩:=o.rank A sc v all ps links fit fresh small arg gate bits old vac nd
  obtain ⟨s₂,q,tr⟩:=PortChart.Exit.Sweeper.Evict.trace (width u.n) s₁ (observed d ds c (physical u.n))
  have hn:=Nat.lt_of_lt_of_le v.buffer.live.positive v.buffer.live.narrow
  obtain ⟨y,second,out⟩:=dischargeRun A sc h.base.space h.base.arena h.base.buffer
    (stream.pass v.arena hn h.guard).cargo (fun _ m=>o.short fit m) tr
  obtain ⟨fin,eq,bound⟩:=o.ownership fit fresh plan (h.act.owned owned) tr
  obtain ⟨st,e⟩:=h.base.restored out
  have g:=h.guard.trans out.guard
  refine ⟨y,s₁,s₂,r,q,first.seq second,st,h.shows,g,h.pre.trans e,stream.pass v.arena hn g,
    h.act,tr,?_,fin,?_,bound,?_⟩
  · unfold Match
    rw [eq]
    exact h.real
  · rw [eq];exact h.vac
  have := PortScanArena.order A.tab u
  have hi:=h.base.space.high
  have key:=PortRoster.bounds A.tab u
  intro i u₀
  have row:queueBase A.tab u+i<positions A.tab u:=by unfold positions physical at *;omega
  exact (out.same _ (by omega) (by omega)).trans (h.bits _ u₀)

#print axioms used.owned
#print axioms Shipment.pass
#print axioms Bundle.installRun
end PortEpoch.Physical.Recut
