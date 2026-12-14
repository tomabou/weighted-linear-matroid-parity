import PortChartRecutStroke
/-! A two-word-per-donor sealed list drives this loop. Its cursor
and endpoint are tape data; neither a witness nor a fuel is supplied. -/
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

open PortSeat (Hooks Locked handle depot)
open PortGauge.Trim.Yard (vault)
open PortSwing (setupRun stripeRun nextBit plusRun)
open PortRole (Words Same bank)
open PortScrub (atStep atRun)
open PortChart.Replay (hop)
open PortArm (slot owner)
open PortClockShift (code)
open PortChart.Exit (Books)
variable {l m n e h S : Nat} {w:Books P} {routes:Nat→List Nat}




open PortChart.Exit.Sweeper.Evict (pairs)
open StencilPivotQueue (words)

def dyes (a:Desk F P) (xs:List Nat) (i:Nat) :=
  a.s.g.block i∈xs.map a.s.g.block

instance : Decidable (dyes a xs i) := by unfold dyes;infer_instance

def Painted (a:Desk F P) (n R:Nat) (x y:Ctrl F P) (xs:List Nat) :=
  ∀i∈a.shelf.axes,y.index (bank n R+i)=
    if dyes a xs i then lifted a i else x.index (bank n R+i)

def Synced (a:Desk F P) (n R:Nat) (x:Ctrl F P) :=
  ∀i∈a.shelf.axes,∀l∈a.shelf.axes,
    x.index (slot (mark n R) i)=x.index (slot (mark n R) l) ↔ a.s.g.block i=a.s.g.block l

theorem synced (v:AwakeView a d ms ds)
    (dir:Directory (mark n R) (physical n) x d.s)
    (bd:∀i∈a.shelf.axes,i<physical n) : Synced a n R x := by
  intro i mi l ml
  rw [dir.slots.addr i (bd _ mi),dir.slots.addr l (bd _ ml),←v.same mi ml]
  unfold owner;omega

theorem Synced.copy (h:Synced a n R x) (bd:∀i∈a.shelf.axes,i<physical n)
    (lo:49≤R) (eq:∀j,49≤j→j<bank n R→y.index j=x.index j) : Synced a n R y := by
  intro i mi l ml
  have :=bd i mi
  have :=bd l ml
  rw [eq (slot _ i) (by unfold slot mark;omega) (by unfold slot mark bank;omega),
    eq (slot _ l) (by unfold slot mark;omega) (by unfold slot mark bank;omega)]
  exact h _ mi _ ml

def rowLoop := loop (.le 20 19) stroke
def rowCost (n k:Nat) := (145*physical n+32)*k+1

theorem rowRun (sc:Scalars P) (u:Input F P) (lo:49≤R)
    (size:x.index 1=physical n) (ptr:x.index 12=mark n R)
    (reg:x.index (R+298*physical n)=vault n R) (high:mark n R≤vault n R)
    (sep:bank n R+physical n≤handle n R)
    (bd:∀i∈a.shelf.axes,i<physical n) (read:Synced a n R x)
    (signals:∀l∈xs,l∈a.shelf.axes ∧ Signal a x n R l)
    (lower:49≤p) (upper:p+2*xs.length≤bank n R)
    (start:x.index 19=p) (last:x.index 20=p+2*xs.length)
    (data:words (tape x) p (pairs xs)) :
    ∃y,Runs sc u rowLoop x y (rowCost n xs.length) ∧ Stroke x y n R ∧
      Painted a n R x y xs := by
  induction xs generalizing x p with
  | nil =>
    have stop:test x (.le 20 19):=by simp [test,start,last]
    exact ⟨x,Runs.stop sc u stop _,Stroke.refl _ _ _,fun _ _=>by simp [dyes]⟩
  | cons l xs ih =>
    have head:x.index p=l:=data.1
    have rest:words (tape x) (p+2) (pairs xs):=data.2.2
    obtain ⟨ml,sig⟩:=signals l List.mem_cons_self
    obtain ⟨m,g,h,idx,write⟩:=strokeRun sc u size ptr (by rw [start,head] : x.index (x.index 19)=l)
      sig lo reg high
    rw [List.length_cons] at upper last
    have h₀:¬test x (.le 20 19):=by rw [test,start,last];omega
    have alarm:=h.high (R+298*physical n) (by omega) (.inr (by unfold bank;omega))
    have nextData:words (tape m) (p+2) (pairs xs):=by
      apply StencilPivotQueue.copy rest
      intro i li hi
      simp only [pairs,List.length_map] at hi
      exact h.high i (by omega) (.inl (by omega))
    obtain ⟨y,r,e,t⟩:=ih ((h.low lo 1 (by decide)).trans size)
      ((h.low lo 12 (by decide)).trans ptr) (alarm.trans reg)
      (read.copy bd lo (fun i l b=>h.high i l (.inl b)))
      (fun i mi=>by
        obtain ⟨on,s⟩:=signals i (List.mem_cons_of_mem _ mi)
        exact ⟨on,s.keep sep lo (fun j a b=>h.high j a (.inr b))⟩)
      (p:=p+2) (by omega) (by omega) (by rw [idx,start]) (by rw [h.low lo 20 (by decide),last];omega)
      nextData
    refine ⟨y,(Runs.again h₀ g r).mono (by simp only [rowCost,List.length_cons,Nat.mul_succ];omega),
      h.trans e,?_⟩
    intro i mi
    rw [t _ mi,write _ (bd _ mi),sig.shade (fun _ m=>read _ m _ ml) mi]
    simp only [dyes,List.map_cons,List.mem_cons]
    grind

#print axioms synced
#print axioms Synced.copy
#print axioms rowRun
end PortEpoch.Physical.Recut
