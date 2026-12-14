import PortOwnerDeclare
/-! One complete seat transaction. The raw owner is the bounded half-label i/2, independent of all historical calibration offsets. -/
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

def transaction:=present ;;ₚ pave

def cell (T N i : Nat) := owner T N (i/2)
def stamp (T N i : Nat) := bank T N+i/2
def patchAt (x : Ctrl F P) (T U M C W i m d₀ t₀ o N : Nat)
    (found : Option (Nat×Nat)) (y : Ctrl F P) :=
  (∀l,l<N→y.index (T+2*l)=
    if hitAt x i m t₀ l (M+l) (C+l) then o else x.index (T+2*l)) ∧
  (∀l,l<N→y.index (U+l)=
    if hitAt x i m t₀ l (M+l) (C+l) then color x l d₀ m (W+l) found else x.index (U+l))

structure Entered (x y : Ctrl F P) (T U M C H N i m t₀ r : Nat) (xs : Legs) : Prop where
  tag : y.index (stamp T N i)=m
  link : y.index (cell T N i+1)=earlier (probe (stem i m) r xs) T (x.index (cell T N i+1))
  gate : y.index (cell T N i+2)=inlet (probe (stem i m) r xs) (x.index (cell T N i+2))
  painted : patchAt x T U M C (stripe x m M H (stem i m)) i m (stem i m) t₀
    (cell T N i) N (probe (stem i m) r xs) y
  keep : ∀p,spare p→p≠stamp T N i→p≠cell T N i+1→p≠cell T N i+2→
    (∀l,l<N→p≠T+2*l ∧ p≠U+l)→y.index p=x.index p
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem transactionRun (sc : Scalars P) (u : Input F P)
    (f : Fixed x T U M C H N) (list : Stated x S r g t₀ y₀ xs)
    (seat : x.index 18=i) (hdr : x.index 19=cell T N i) (donor : x.index 20=stamp T N i)
    (tag : x.index 23=m) (even : i%2=0) (small : i<N)
    (room : Grounds T U M C H N) (high : U+N≤S)
    (short : r<N) (legs : ∀a b,(a,b)∈xs→b<N) (len : xs.length≤N)
    (bd : stem i m<N) (hi : U+N≤stripe x m M H (stem i m)) :
    ∃y,Runs sc u transaction x y (105*N+37) ∧ Entered x y T U M C H N i m t₀ r xs:=by
  obtain ⟨m₀,m₁,m₂,m₃,m₄⟩:=room
  have l₀ : T+2*N≤cell T N i:=by unfold cell owner;omega
  have l₁ : cell T N i+2<stamp T N i:=by unfold cell owner stamp bank;omega
  have l₂ : stamp T N i<U:=by unfold stamp bank;omega
  obtain ⟨z,p,h⟩:=presentRun sc u f list seat hdr donor tag even (by omega) l₁ (by omega) short legs
  have prev (p : Nat) (l : p≤22 ∧ p≠11 ∨ 30≤p ∧ p≤35) : z.index p=x.index p :=
    h.keep _ (by unfold spare;omega) (by omega) (by omega) (by omega)
  have next (p : Nat) (v : U≤p) : z.index p=x.index p:=
    h.keep _ (by unfold spare;omega) (by omega) (by omega) (by omega)
  have eq : stripe z m M H (stem i m) = stripe x m M H (stem i m) := by
    rw [stripe,stripe,next _ (by omega)]
  obtain ⟨y,q,a⟩:=paveRun sc u (f.move (fun p l no=>prev p (by omega)))
    ((prev _ (by decide)).trans seat) ((prev _ (by decide)).trans hdr) h.tag h.stem
    ((prev _ (by decide)).trans list.tip) h.result ⟨m₀,m₁,m₂,m₃,m₄⟩ bd
    (by rw [eq];exact hi)
  rw [eq] at a
  have agrees (l : Nat) : hitAt z i m t₀ l (M+l) (C+l) ↔ hitAt x i m t₀ l (M+l) (C+l):=by
    rw [hitAt,hitAt,next _ (by omega),next _ (by omega)]
  have keep (j : Nat) (low : T+2*N≤j) (up : j<U) : y.index j=z.index j :=
    a.keep _ (by unfold spare;omega) (fun l hl=>by omega)
  refine ⟨y,(p.seq q).mono (by omega),(keep _ (by omega) l₂).trans h.donor,
    (keep _ (by omega) (by omega)).trans h.link,(keep _ (by omega) (by omega)).trans h.gate,
    ⟨?_,?_⟩,fun p sp ne n e sk=>(a.keep _ sp sk).trans (h.keep _ sp ne n e),
    a.field.trans h.field,a.val.trans h.val,a.res.trans h.res⟩
  · intro l ml
    rw [a.slot _ ml,h.keep _ (by unfold spare;omega) (by omega) (by omega) (by omega)]
    simp only [agrees l]
  intro l ml
  rw [a.side _ ml,next _ (by omega)]
  simp only [agrees l]
  unfold color
  rw [next _ (by omega)]

#print axioms transactionRun

end Arm

end PortOwnerView

