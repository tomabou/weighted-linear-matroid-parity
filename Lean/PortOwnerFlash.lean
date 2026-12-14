import PortOwnerTint
/-! A single masked owner and role update. The only tape writes outside cursor registers are one slot and one role cell. -/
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

def hitAt (x : Ctrl F P) (i m h j M C : Nat) :=
  fits i m j h (x.index M) (x.index C)
instance (x : Ctrl F P) (i m h j M C : Nat) : Decidable (hitAt x i m h j M C) := by
  unfold hitAt fits;infer_instance

def color (x : Ctrl F P) (j d m W : Nat) (found : Option (Nat×Nat)) :=
  PortClockShift.code (stance j d m (x.index W) found)
def blink:=block [.get 42 39,.get 43 40,.get 44 41]
def patch:=block [.save 37 19,.save 38 46]
def flash:=(blink ;;ₚ tint) ;;ₚ pick.branch patch (block [])

structure Paint (x : Ctrl F P) (i m d₀ h o : Nat) (found : Option (Nat×Nat)) : Prop where
  zero : x.index 16=0
  one : x.index 17=1
  seat : x.index 18=i
  owner : x.index 19=o
  mask : x.index 23=m
  stem : x.index 24=d₀
  tip : x.index 34=h
  foundAt : outcome x found
  next : x.index 45=i+1

theorem outcomeMove (e : outcome x found) (p : ∀i,i≤28→y.index i=x.index i) : outcome y found := by
  cases found with
  | none => exact (p _ (by decide)).trans e
  | some h =>
    obtain ⟨a,b⟩:=h
    exact ⟨(p _ (by decide)).trans e.1,(p _ (by decide)).trans e.2.1,(p _ (by decide)).trans e.2.2⟩

theorem Paint.move (a : Paint x i m d₀ t₀ o found)
    (p : ∀i,i≤34 ∨ i=45→y.index i=x.index i) : Paint y i m d₀ t₀ o found :=
  ⟨(p _ (by decide)).trans a.zero,(p _ (by decide)).trans a.one,(p _ (by decide)).trans a.seat,
    (p _ (by decide)).trans a.owner,(p _ (by decide)).trans a.mask,(p _ (by decide)).trans a.stem,
    (p _ (by decide)).trans a.tip,outcomeMove a.foundAt (fun i h=>p i (.inl (by omega))),
    (p _ (by decide)).trans a.next⟩

structure Cursor (x : Ctrl F P) (j T U M C W : Nat) : Prop where
  pos : x.index 36=j
  slot : x.index 37=T
  side : x.index 38=U
  test : x.index 39=M
  tag : x.index 40=C
  bit : x.index 41=W

structure Flashed (x y : Ctrl F P) (T U M C W i m d₀ t₀ o j : Nat) (found : Option (Nat×Nat)) : Prop where
  slot : y.index T=if hitAt x i m t₀ j M C then o else x.index T
  side : y.index U=if hitAt x i m t₀ j M C then color x j d₀ m W found else x.index U
  keep : ∀l,(l<42 ∨ l=45 ∨ 46<l)→l≠T→l≠U→y.index l=x.index l
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem flashRun (sc : Scalars P) (u : Input F P) (a : Paint x i m d₀ t₀ o found)
    (c : Cursor x j T U M C W) (low : 49≤T) (high : T<U)
    (m₁ : 49≤C) (m₂ : 49≤W) :
    ∃y,Runs sc u flash x y 73 ∧ Flashed x y T U M C W i m d₀ t₀ o j found := by
  let z:=setI (setI (setI x 42 (x.index M)) 43 (x.index C)) 44 (x.index W)
  have h : Runs sc u blink x z 3:=by
    have eq : after sc x [.get 42 39,.get 43 40,.get 44 41]=z:=by
      simp [after,act,setI,put,z,c.test,c.tag,c.bit,show C≠42 by omega,
        show W≠42 by omega,show W≠43 by omega]
    rw [←eq];exact straight sc u x _
  have k0 (l : Nat) (hl : l<42 ∨ 44<l) : z.index l=x.index l:=by
    unfold z;repeat rw [set_ne _ _ (by omega)]
  have atZ:=a.move (y:=z) (fun l e=>k0 l (by omega))
  have q:=tintRun sc u atZ.foundAt atZ.zero atZ.one
  have col : PortClockShift.code (tone z found)=color x j d₀ m W found:=by
    rw [tone,k0 36 (by decide),c.pos,atZ.stem,atZ.mask];rfl
  rw [col] at q
  let v:=setI z 46 (color x j d₀ m W found)
  have k1 (l : Nat) (hl : l<42 ∨ l=45 ∨ 46<l) : v.index l=x.index l:=
    (set_ne _ _ (by omega)).trans (k0 l (by omega))
  have atV:=a.move (y:=v) (fun l e=>k1 l (by omega))
  have go : Form.ok v pick=true ↔ hitAt x i m t₀ j M C := by
    rw [pickCorrect v atV.zero atV.one (atV.next.trans (by rw [atV.seat])),atV.seat,
      atV.mask,k1 36 (by decide),c.pos,atV.tip]
    simp only [v,z,setI,put,hitAt,show (42:Nat)≠46 by decide,
      show (42:Nat)≠44 by decide,show (42:Nat)≠43 by decide,show (43:Nat)≠46 by decide,
      show (43:Nat)≠44 by decide,↓reduceIte]
  by_cases yes : hitAt x i m t₀ j M C
  · let w:=setI (setI v T o) U (color x j d₀ m W found)
    have write : Runs sc u patch v w 2:=by
      have eq : after sc v [.save 37 19,.save 38 46]=w:=by
        have p : v.index 46=color x j d₀ m W found:=set_eq _ _ _
        simp [after,act,setI,put,w,k1 37 (by decide),k1 38 (by decide),c.slot,c.side,atV.owner,p,
          show 38≠T by omega,show 46≠T by omega]
      rw [←eq];exact straight sc u v _
    refine ⟨w,((h.seq q).seq (Form.take (go.mpr yes) write _)).mono (by decide),?_,?_,?_,rfl,rfl,rfl⟩
    · rw [ite_eq_left yes];unfold w;rw [set_ne _ _ (by omega),set_eq]
    · rw [ite_eq_left yes];exact set_eq _ _ _
    intro l hl v₁ v₂
    unfold w;rw [set_ne _ _ v₂,set_ne _ _ v₁,k1 l hl]
  have skip₀ : Runs sc u (block []) v v 0:=straight sc u v _
  refine ⟨v,((h.seq q).seq (Form.leave (mt go.mp yes) skip₀ _)).mono (by decide),?_,?_,
    fun l hl _ _=>k1 l hl,rfl,rfl,rfl⟩
  · rw [ite_eq_right yes];exact k1 _ (by omega)
  rw [ite_eq_right yes];exact k1 _ (by omega)

#print axioms flashRun

end Arm

end PortOwnerView

