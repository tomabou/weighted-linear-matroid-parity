import PortOwnerBrush
/-! Survey every slot for one unit using fixed constants and high stripes. The cost is linear in the physical dimension, even when the route is deep. -/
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

def spare (p : Nat) := p≠11 ∧ (p≤22 ∨ 30≤p ∧ p≤35 ∨ 49≤p)

structure Grounds (T U M C H N : Nat) : Prop where
  low : 49≤T
  slots : T+9*N≤U
  mask : U+N≤M
  row : U+N≤C
  hooks : U+N≤H

structure Paved (x y : Ctrl F P) (T U M C W i m d₀ t₀ o N : Nat)
    (found : Option (Nat×Nat)) : Prop where
  slot : ∀l,l<N→y.index (T+2*l)=
    if hitAt x i m t₀ l (M+l) (C+l) then o else x.index (T+2*l)
  side : ∀l,l<N→y.index (U+l)=
    if hitAt x i m t₀ l (M+l) (C+l) then color x l d₀ m (W+l) found else x.index (U+l)
  keep : ∀p,spare p→(∀l,l<N→p≠T+2*l ∧ p≠U+l)→y.index p=x.index p
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem paveRun (sc : Scalars P) (u : Input F P) (f : Fixed x T U M C H N)
    (a : x.index 18=i) (b : x.index 19=o) (c : x.index 23=m) (d : x.index 24=d₀)
    (e : x.index 34=t₀) (out : outcome x found) (room : Grounds T U M C H N)
    (small : d₀<N) (hi : U+N≤stripe x m M H d₀) :
    ∃y,Runs sc u pave x y (86*N+16) ∧ Paved x y T U M C (stripe x m M H d₀)
      i m d₀ t₀ o N found:=by
  obtain ⟨l₀,l₁,l₂,l₃,l₄⟩:=room
  obtain ⟨y₁,p,beg,keep,fs,vs,rs⟩:=brushRun sc u f (by omega) c d small
  have now : outcome y₁ found:=by
    cases found with
    | none =>exact (keep _ (by decide) (by decide)).trans out
    | some v =>
      obtain ⟨j,k⟩:=v
      exact ⟨(keep _ (by decide) (by decide)).trans out.1,
        (keep _ (by decide) (by decide)).trans out.2.1,
        (keep _ (by decide) (by decide)).trans out.2.2⟩
  obtain ⟨z,q,cr,paint,k₀,fg,vg,rg⟩:=paintStartRun sc u
    (f.move (y:=y₁) (fun i h n=>keep _ n (by omega))) ((keep _ (by decide) (by decide)).trans a)
    ((keep _ (by decide) (by decide)).trans b) ((keep _ (by decide) (by decide)).trans c)
    ((keep _ (by decide) (by decide)).trans d) ((keep _ (by decide) (by decide)).trans e) now beg
  have old (p : Nat) (sp : spare p) : z.index p=x.index p:=by
    unfold spare at sp
    exact (k₀ _ (by omega)).trans (keep _ sp.1 (by omega))
  obtain ⟨y,r,h⟩:=strokeRun sc u N paint cr (by rw [old 1 (by unfold spare;decide),f.dim,Nat.zero_add])
    l₀ (by omega) l₂ l₃ hi
  have ht (l : Nat) : hitAt z i m t₀ (0+l) (M+l) (C+l) ↔ hitAt x i m t₀ l (M+l) (C+l):=by
    rw [hitAt,hitAt,old _ (by unfold spare;omega),old _ (by unfold spare;omega),Nat.zero_add]
  refine ⟨y,((p.seq q).seq r).mono (by omega),?_,?_,?_,h.field.trans (fg.trans fs),
    h.val.trans (vg.trans vs),h.res.trans (rg.trans rs)⟩
  · intro l m
    rw [h.slot l m,old _ (by unfold spare;omega)]
    simp only [ht l]
  · intro l m
    rw [h.side l m,old _ (by unfold spare;omega)]
    simp only [ht l]
    unfold color
    rw [old _ (by unfold spare;omega),Nat.zero_add]
  intro p s no
  exact (h.keep _ (by unfold spare at s;omega) no).trans (old _ s)

#print axioms paveRun

end Arm

end PortOwnerView

