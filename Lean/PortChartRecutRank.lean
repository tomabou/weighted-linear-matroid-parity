import PortChartRecutStem
/-! The branch on the encoded parent implements the exact shelf
semantics. The branch certificate also records whether a rank operation
really took place, together with its actual reset count. -/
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
open PortClipVacant (Zero)
open PortRoster.Stem (encode)
open PortClip (program Feed cost cmd normalFee sourceFee)

def operation (s:Store F) (a d:Desk F P) (c:Cutout) (k p:Nat) :=
  PortClip.edit (eval s) (d.tag c (2*k) (2*k+1))
    (PortClip.key a.shelf (d.tag c (2*k) (2*k+1)) p)

def used (n:Nat) (a d:Desk F P) (c:Cutout) (k:Nat) (s s₁:Store F) (r:Nat) :=
  (a.s.before c=none ∧ s₁=s ∧ r=0) ∨
    ∃p,a.s.before c=some p ∧
      FiveStoreBudget.tick (width n) s (operation s a d c k p)=some (s₁,r)

structure Rank (t:Table) (u:Input F P) (R:Nat) (a d:Desk F P) (c:Cutout) (k:Nat)
    (x y:Ctrl F P) (s s₁:Store F) (rr:Roster) (xs:List Nat) (r:Nat) : Prop where
  base:Base t u R y s₁ (placed rr a d c k) xs
  shows:Shows (physical u.n) (placed rr a d c k) false
    (a.clip c (2*k) (2*k+1)).shelf.rows (a.clip c (2*k) (2*k+1)).shelf.cols
  guard:Guard t u x y
  pre:Prefix t u x y
  act:used u.n a d c k s s₁ r
  real:Match (a.clip c (2*k) (2*k+1)) s₁
  vac:Zero (eval s₁) xs
  bits:∀i,i<physical u.n→y.index (queueBase t u+i)=x.index (queueBase t u+i)

theorem Bundle.rank (o:Bundle a d ms ds b i j c) (A:Recipe .rect (2*K) (4*K+1)) (sc:Scalars P)
    (v:Base A.tab u R x s rr (k::xs))
    (all:Shows (physical u.n) rr false a.shelf.rows a.shelf.cols)
    (ps:a.shelf.Sparse) (links:a.s.Links a.shelf.M)
    (fit:∀i∈a.shelf.axes,i<physical u.n)
    (fresh:a.shelf.Fresh (a.tag c (2*k) (2*k+1))) (small:2*k+1<physical u.n)
    (arg:x.index 24=encode (d.s.before c)) (gate:x.index 25=d.s.mouth c)
    (bits:PortClip.mask A.tab u (d.tag c (2*k) (2*k+1)).inside x)
    (old:Match a s) (vac:Zero (eval s) (k::xs)) (nd:(k::xs).Nodup) :
    ∃y s₁ r,Runs sc u (program A) x y (normalFee A u.n r) ∧
      Rank A.tab u R a d c k x y s s₁ rr xs r := by
  obtain ⟨m,e,leg,pre,v₁,shows⟩:=o.take sc v all ps fit fresh small arg
  have ptr:=leg.parent.trans arg
  rw [o.before] at ptr
  cases nm:a.s.before c with
  | none =>
    have test:PortChart.test m (.le 24 11):=by rw [PortChart.test,ptr,nm,leg.clear];decide
    refine ⟨m,s,0,(e.seq (Runs.yes test (Runs.skip sc u m) (cmd A))).mono
      (by unfold normalFee;omega),v₁,shows,leg.guard,pre,.inl ⟨nm,rfl,rfl⟩,?_,vac.pop,leg.bits⟩
    have eq:(a.clip c (2*k) (2*k+1)).shelf=a.shelf:=by
      change a.shelf.applyClip (a.tag c (2*k) (2*k+1))=_
      rw [Shelf.applyClip,show (a.tag c (2*k) (2*k+1)).stem=none from nm]
    unfold Match
    rw [eq]
    exact old
  | some p =>
    rw [nm,encode] at ptr
    have test:¬PortChart.test m (.le 24 11):=by rw [PortChart.test,ptr,leg.clear];omega
    have feed:Feed A.tab u (d.tag c (2*k) (2*k+1)) p m:=
      ⟨leg.tip,leg.bud,ptr,leg.gate.trans gate,
        fun i hi=>(leg.bits i hi).trans (bits i hi),Nat.lt_trans (Nat.lt_succ_self _) leg.high,leg.high⟩
    obtain ⟨y,s₁,r,g,act,out⟩:=PortClip.run A sc v₁.space.toLayout v₁.buffer feed v₁.encoded
      (o.before.trans nm) fresh.2.2 (o.legal ps links nm fit old)
    obtain ⟨real,empty⟩:=o.restore ps links nm old vac nd act
    refine ⟨y,s₁,r,(e.seq (Runs.no test g skip)).mono (by unfold normalFee;omega),
      v₁.done out,shows,leg.guard.trans (Guard.relinked out.frame),
      pre.trans (v₁.prefix out),.inr ⟨p,nm,act⟩,real,empty,?_⟩
    have := PortScanArena.order A.tab u
    have hi:=v₁.space.high
    have key:=PortRoster.bounds A.tab u
    intro i u₀
    have row:queueBase A.tab u+i<positions A.tab u:=by unfold positions physical at *;omega
    exact (returnFixed out _ (by omega) (by omega)).trans (leg.bits _ u₀)

#print axioms Bundle.rank
end PortEpoch.Physical.Recut
