import PortOwnerPave
/-! Write the new (possibly empty) tag, identify the physical stem, search the preserved itinerary, then populate the two live pointers before exposing any new roles. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

variable {found : Option (Nat×Nat)}

def declare := block [.save 20 23] ;;ₚ
  equal 23 16 (block [.mov 24 18]) (block [.mov 24 23,.dec 24])
def present := (declare ;;ₚ seek) ;;ₚ imprint

theorem declareRun (sc : Scalars P) (u : Input F P) (zero : x.index 16=0)
    (atSlot : x.index 20=K) (low : 49≤K) (tag : x.index 23=m)
    (seat : x.index 18=i) (even : i%2=0) :
    ∃y,Runs sc u declare x y 6 ∧ y.index K=m ∧ y.index 24=stem i m ∧
      (∀l,l≠24→l≠K→y.index l=x.index l) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  let z:=setI x K m
  have s : Runs sc u (block [.save 20 23]) x z 1:=by
    unfold z;rw [←atSlot,←tag];exact straight sc u x _
  have keep (l : Nat) (h:l≠K) : z.index l=x.index l:=set_ne _ _ h
  have z₁:=(keep 16 (by omega)).trans zero
  have z₂:=(keep 23 (by omega)).trans tag
  have z₃:=(keep 18 (by omega)).trans seat
  by_cases hit:m=0
  · let v:=setI z 24 (z.index 18)
    have a : Runs sc u (block [.mov 24 18]) z v 1:=straight sc u z _
    refine ⟨v,(s.seq (Runs.eq (z₂.trans (hit.trans z₁.symm)) a _)).mono (by decide),
      (set_ne _ _ (by omega)).trans (set_eq _ _ _),?_,
      fun l m e=>(set_ne _ _ m).trans (keep _ e),rfl,rfl,rfl⟩
    rw [stem,ite_eq_left hit];unfold v;rw [set_eq,z₃];omega
  let v:=setI (setI z 24 (z.index 23)) 24 (z.index 23-1)
  have a : Runs sc u (block [.mov 24 23,.dec 24]) z v 2:=straight sc u z _
  refine ⟨v,s.seq (Runs.ne (show z.index 23≠z.index 16 by omega) a _),?_,?_,
    fun l m e=>(set_ne _ _ m).trans ((set_ne _ _ m).trans (keep _ e)),rfl,rfl,rfl⟩
  · unfold v;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)];exact set_eq _ _ _
  rw [stem,ite_eq_right hit];unfold v;rw [set_eq,z₂]

structure Presented (x y : Ctrl F P) (T K o m d₀ : Nat) (found : Option (Nat×Nat)) : Prop where
  result : outcome y found
  donor : y.index K=m
  tag : y.index 23=m
  stem : y.index 24=d₀
  link : y.index (o+1)=earlier found T (x.index (o+1))
  gate : y.index (o+2)=inlet found (x.index (o+2))
  keep : ∀i,spare i→i≠K→i≠o+1→i≠o+2→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem presentRun (sc : Scalars P) (u : Input F P)
    (f : Fixed x T U M C H N) (list : Stated x S r g t₀ y₀ xs)
    (seat : x.index 18=i) (hdr : x.index 19=o) (donor : x.index 20=K)
    (tag : x.index 23=m) (even : i%2=0) (low : 49≤o) (sep : o+2<K) (high : K<S)
    (small : r<N) (legs : ∀a b,(a,b)∈xs→b<N) :
    ∃y,Runs sc u present x y (14*xs.length+5*N+21) ∧
       Presented x y T K o m (stem i m) (probe (stem i m) r xs) := by
  obtain ⟨z,p,t,s,h,hs,vs,rs⟩:=declareRun sc u f.zero donor (by omega) tag seat even
  have tape : Stated z S r g t₀ y₀ xs :=
    ⟨(h _ (by decide) (by omega)).trans list.left,(h _ (by decide) (by omega)).trans list.right,
     (h _ (by decide) (by omega)).trans list.stem,(h _ (by decide) (by omega)).trans list.gate,
     (h _ (by decide) (by omega)).trans list.tip,(h _ (by decide) (by omega)).trans list.mate,
     list.source.copy (fun _ e _=>h _ (by omega) (by omega))⟩
  obtain ⟨v,q,sk⟩:=seekRun sc u tape s (by omega)
  have stay (i : Nat) (a : spare i ∨ i=23) (b : i≠K) : v.index i=x.index i:=by
    unfold spare at a
    exact (sk.keep _ (by omega)).trans (h i (by omega) b)
  obtain ⟨y,w,e⟩:=imprintRun sc u sk.result
    ((stay _ (by unfold spare;decide) (by omega)).trans f.slot)
    ((stay _ (by unfold spare;decide) (by omega)).trans hdr) low
    ((stay _ (by unfold spare;decide) (by omega)).trans f.zero) (probeSmall xs small legs)
  refine ⟨y,((p.seq q).seq w).mono (by omega),?_,
    (e.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((sk.keep _ (by omega)).trans t),
    (e.keep _ (by decide) (by decide) (by decide) (by omega) (by omega)).trans
      ((stay _ (.inr rfl) (by omega)).trans tag),
    (e.keep _ (by decide) (by decide) (by decide) (by omega) (by omega)).trans
      ((sk.keep _ (by decide)).trans s),?_,?_,?_,e.field.trans (sk.field.trans hs),
      e.val.trans (sk.val.trans vs),e.res.trans (sk.res.trans rs)⟩
  · have p (i : Nat) (l : 25≤i ∧ i≤28) : y.index i=v.index i:=
      e.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have a:=sk.result
    revert a
    cases probe (stem i m) r xs with
    | none=>exact fun h=>(p _ (by decide)).trans h
    | some ab=>
      obtain ⟨a,b⟩:=ab
      exact fun h=>⟨(p _ (by decide)).trans h.1,(p _ (by decide)).trans h.2.1,(p _ (by decide)).trans h.2.2⟩
  · rw [e.link,stay _ (by unfold spare;omega) (by omega)]
  · rw [e.gate,stay _ (by unfold spare;omega) (by omega)]
  intro i l n v₁ v₂
  exact (e.keep _ l.1 (by unfold spare at l;omega) (by unfold spare at l;omega) v₁ v₂).trans
    (stay _ (.inl l) n)

#print axioms presentRun

end Arm

end PortOwnerView

