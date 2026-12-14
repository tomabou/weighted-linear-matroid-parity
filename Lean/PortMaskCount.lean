import PortMaskCompile
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Accumulate both sides for orientation by reading the selected
roster once per mask. Codes 3 and 4, not all active cells, are counted. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}

def hits (i : Nat) (L : List Nat) (g : Nat→Bool) := ((PortBitmap.order i L).filter g).length

theorem hits_succ (i : Nat) (L : List Nat) (g : Nat→Bool) :
    hits (i+1) L g=hits i L g+if i∈L ∧ g i=true then 1 else 0 := by
  by_cases h : i∈L <;> cases e : g i <;>
    simp [hits,PortBitmap.order,List.range_succ,List.filter_append,h,e]

theorem hits_eq (perm : (PortBitmap.order N L).Perm L) :
    hits N L g=(L.filter g).length := (perm.filter g).length_eq

def count := equal 12 18 (block [.inc 24]) (equal 12 19 (block [.inc 25]) skip)
def tally := fork (.le 13 20) skip count

structure Tag (N : Nat) (X Y : List Nat) (i : Nat) (g : Nat→Bool) (x : Ctrl F P) : Prop where
  left : x.index 12=3 ↔ i∈X
  right : x.index 12=4 ↔ i∈Y
  bit : x.index 13=(g i).toNat
  a : x.index 18=3
  b : x.index 19=4
  zero : x.index 20=0
  r : x.index 24=hits i X g
  c : x.index 25=hits i Y g

theorem slot (x : Slot) : (x.code=3 ↔ Slot.rows true x=true) ∧ (x.code=4 ↔ Slot.cols true x=true) := by
  cases x <;> decide

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem tallyRun (sc : Scalars P) (u : Input F P) (c : Tag N X Y i g x) :
    ∃ y,Runs sc u tally x y 8 ∧ Untouched x y 24 25 ∧
      y.index 24=hits (i+1) X g ∧ y.index 25=hits (i+1) Y g := by
  rw [hits_succ,hits_succ]
  cases h:g i
  · have stop : test x (.le 13 20) := by rw [test,c.bit,h,c.zero];decide
    exact ⟨x,(Runs.yes stop (Runs.skip sc u _) count).mono (by decide),
      ⟨fun _ _=>rfl,rfl,rfl,rfl⟩,by simp [c.r],by simp [c.c]⟩
  have go : ¬test x (.le 13 20) := by rw [test,c.bit,h,c.zero];decide
  have left : x.index 12=x.index 18 ↔ i∈X := by rw [c.a,c.left]
  have right : x.index 12=x.index 19 ↔ i∈Y := by rw [c.b,c.right]
  by_cases a : i∈X
  · have b : i∉Y := by
      intro q
      have := (c.left.mpr a).symm.trans (c.right.mpr q)
      contradiction
    let y:=setI x 24 (x.index 24+1)
    have r : Runs sc u count x y 3 :=
      Runs.eq (left.mpr a) (straight sc u x [.inc 24]) _
    exact ⟨y,(Runs.no go r skip).mono (by decide),
      ⟨fun _ l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,
      by simp [y,setI,put,c.r,a],by simp [y,setI,put,c.c,b]⟩
  by_cases b : i∈Y
  · let y:=setI x 25 (x.index 25+1)
    have r : Runs sc u count x y 6 := Runs.ne (mt left.mp a)
      (Runs.eq (right.mpr b) (straight sc u x [.inc 25]) skip) _
    exact ⟨y,Runs.no go r skip,⟨fun _ l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,
      by simp [y,setI,put,c.r,a],by simp [y,setI,put,c.c,b]⟩
  have r : Runs sc u count x x 6 := Runs.ne (mt left.mp a)
    (Runs.ne (mt right.mp b) (Runs.skip sc u x) _) _
  exact ⟨x,Runs.no go r skip,⟨fun _ _=>rfl,rfl,rfl,rfl⟩,
    by simp [c.r,a],by simp [c.c,b]⟩

#print axioms tallyRun
#print axioms hits_eq
end Masks
end PortTwin
