import PortMaskCount
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Gather each of the expanded physical membership bits and tally
its row/column position. The alias address bank remains unchanged. -/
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
structure TableData (N M T U D n k : Nat) (w : Books P)
    (X Y : List Nat) (x : Ctrl F P) : Prop where
  map : Target N M T n w x
  lo : 49≤M
  mid : M+N≤U
  bank : U+N≤T
  hi : T+N≤D
  bits : ∀i<N,x.index (M+i)=(w.sets k i).toNat
  rows : ∀i<N,x.index (U+i)=3 ↔ i∈X
  cols : ∀i<N,x.index (U+i)=4 ↔ i∈Y
  dim : x.index 1=N

theorem TableData.keep (d : TableData N M T U D n k w X Y x)
    (a : ∀j,49≤j → j<D → y.index j=x.index j)
    (q : y.index 1=x.index 1) : TableData N M T U D n k w X Y y := by
  have lo:=d.lo
  have mid:=d.mid
  have bank:=d.bank
  have hi:=d.hi
  refine ⟨d.map.keep (fun j l p=>a _ (by omega) (by omega)),lo,mid,bank,hi,?_,?_,?_,q.trans d.dim⟩
  · exact fun i h=>(a _ (by omega) (by omega)).trans (d.bits i h)
  · intro i h;rw [a _ (by omega) (by omega),d.rows i h]
  intro i h;rw [a _ (by omega) (by omega),d.cols i h]

structure Scan (T U D i : Nat) (X Y : List Nat) (g : Nat→Bool) (x : Ctrl F P) : Prop where
  count : x.index 14=i
  role : x.index 16=U+i
  ptr : x.index 17=T+i
  three : x.index 18=3
  four : x.index 19=4
  zero : x.index 20=0
  dst : x.index 21=D+i
  row : x.index 24=hits i X g
  col : x.index 25=hits i Y g

def read := block [.get 13 17,.get 13 13,.get 12 16]
def emit := block [.save 21 13,.inc 14,.inc 16,.inc 17,.inc 21]
def write := (read ;;ₚ tally) ;;ₚ emit

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem readRun (sc : Scalars P) (u : Input F P) (a : TableData N M T U D n k w X Y x)
    (q : Scan T U D i X Y (w.zones n k) x) (lt : i<N) :
    ∃ y,Runs sc u read x y 3 ∧ Untouched x y 12 13 ∧ Tag N X Y i (w.zones n k) y := by
  have lo:=a.lo
  have mid:=a.mid
  have bank:=a.bank
  have hi:=a.hi
  have ptr:=a.map.data _ lt
  have cell:=a.bits _ (a.map.room _ lt)
  let y:=after sc x [.get 13 17,.get 13 13,.get 12 16]
  have bit : y.index 13=(w.zones n k i).toNat := by
    simp [y,after,act,setI,put,Books.zones,q.ptr,ptr,cell,show M+w.copied n i≠13 by omega]
  have role : y.index 12=x.index (U+i) := by
    simp [y,after,act,setI,put,q.role,show U+i≠13 by omega]
  refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,rfl⟩,
    ⟨by rw [role,a.rows i lt],by rw [role,a.cols i lt],bit,q.three,q.four,q.zero,q.row,q.col⟩⟩
  intro j h
  simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]

theorem writeRun (sc : Scalars P) (u : Input F P) (a : TableData N M T U D n k w X Y x)
    (q : Scan T U D i X Y (w.zones n k) x) (lt : i<N) :
    ∃ y,Runs sc u write x y 16 ∧ Region (D+i) 1 x y ∧
       y.index (D+i)=(w.zones n k i).toNat ∧ Scan T U D (i+1) X Y (w.zones n k) y ∧
       y.index 47=x.index 47 ∧ y.index 48=x.index 48 ∧ y.index 27=x.index 27 ∧
       ∀j,26≤j → j≤48 → y.index j=x.index j := by
  have lo:=a.lo
  have mid:=a.mid
  have bank:=a.bank
  have hi:=a.hi
  obtain ⟨v,e,f,c⟩:=readRun sc u a q lt
  obtain ⟨z,b,r,row,col⟩:=tallyRun sc u c
  have before (j : Nat) (side : j<12 ∨ 13<j) (d : j<24 ∨ 25<j) :
      z.index j=x.index j := (r.same _ d).trans (f.same _ side)
  have dst := (before 21 (by decide) (by decide)).trans q.dst
  have bit := (r.same 13 (by decide)).trans c.bit
  let y:=after sc z [.save 21 13,.inc 14,.inc 16,.inc 17,.inc 21]
  have p : Runs sc u emit z y 5 := straight sc u z _
  have same (j : Nat) (h : j<14 ∨ 21<j) (n : j≠D+i) : y.index j=z.index j := by
    simp only [y,after,act,dst];repeat rw [set_ne _ _ (by omega)]
  have keep (j : Nat) (h : j<12 ∨ j=22 ∨ 25<j) (n : j≠D+i) : y.index j=x.index j :=
    (same j (by omega) n).trans (before j (by omega) (by omega))
  refine ⟨y,(e.seq b).seq p,⟨fun j s h=>keep _ (by omega) (by omega),
    r.field.trans f.field,r.val.trans f.val,r.res.trans f.res⟩,?_,
    ⟨?_,?_,?_,?_,?_,?_,?_,(same _ (by decide) (by omega)).trans row,
      (same _ (by decide) (by omega)).trans col⟩,
    keep _ (by decide) (by omega),keep _ (by decide) (by omega),keep _ (by decide) (by omega),fun _ a b=>keep _ (by omega) (by omega)⟩
  · simp [y,after,act,setI,put,dst,bit,show D+i≠14 by omega,show D+i≠16 by omega,
      show D+i≠17 by omega,show D+i≠21 by omega]
  · have p := (before 14 (by decide) (by decide)).trans q.count
    simp [y,after,act,setI,put,dst,p,show 14≠D+i by omega]
  · have p := (before 16 (by decide) (by decide)).trans q.role
    simp [y,after,act,setI,put,dst,p,show 16≠D+i by omega];omega
  · have p := (before 17 (by decide) (by decide)).trans q.ptr
    simp [y,after,act,setI,put,dst,p,show 17≠D+i by omega];omega
  · have p := (before 18 (by decide) (by decide)).trans q.three
    simp [y,after,act,setI,put,dst,p,show 18≠D+i by omega]
  · have p := (before 19 (by decide) (by decide)).trans q.four
    simp [y,after,act,setI,put,dst,p,show 19≠D+i by omega]
  · have p := (before 20 (by decide) (by decide)).trans q.zero
    simp [y,after,act,setI,put,dst,p,show 20≠D+i by omega]
  simp [y,after,act,setI,put,dst,show 21≠D+i by omega];omega

#print axioms readRun
#print axioms writeRun
end Masks
end PortTwin
