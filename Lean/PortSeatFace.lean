import PortSeatStart
/-! The immutable indexed surface for a post-gauge child or parent unit.
The cut and the retained route are distinct physical stripes. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}

structure Face (n R : Nat) (x : Ctrl F P) (B : Nat) (w : Books P) (routes : Nat→List Nat) (k : Nat) : Prop where
  low : R+281*physical n≤B
  key : x.index (B+4)=k
  donor : x.index (B+6)=bud w k
  bitBase : R+281*physical n≤x.index (B+3)
  gateBase : R+281*physical n≤x.index (B+1)
  bit : ∀i<physical n,x.index (x.index (B+3)+i)=(w.sets k i).toNat
  gate : ∀i<physical n,w.sets k i=true→
    x.index (x.index (B+1)+i)=(decide (i∈routes k)).toNat

def Faces (n R : Nat) (x : Ctrl F P) (w : Books P) (routes : Nat→List Nat) : Nat→List Nat→Prop
  | _,[] => True
  | B,k::ks => Face n R x B w routes k ∧ Faces n R x w routes (B+7) ks

theorem Face.move (b : Face n R x B w routes k)
    (keep : ∀j,R+281*physical n≤j→y.index j=x.index j) :
    Face n R y B w routes k := by
  have bo := b.low
  have cm := keep (B+3) (by omega)
  have rm := keep (B+1) (by omega)
  refine ⟨bo,(keep _ (by omega)).trans b.key,(keep _ (by omega)).trans b.donor,
    cm.symm ▸ b.bitBase,rm.symm ▸ b.gateBase,?_,?_⟩
  · intro i lt
    rw [cm,keep _ (by have := b.bitBase;omega),b.bit _ lt]
  intro i lt f
  rw [rm,keep _ (by have := b.gateBase;omega),b.gate _ lt f]

theorem Faces.move (b : Faces n R x w routes B xs)
    (keep : ∀j,R+281*physical n≤j→y.index j=x.index j) :
    Faces n R y w routes B xs := by
  induction xs generalizing B with
  | nil => trivial
  | cons k ks ih => exact ⟨b.1.move keep,ih b.2⟩

structure Fits (u : Input F P) (R : Nat) (w : Books P) : Prop where
  room : 128≤R
  bound : ∀k∈w.cs,grand u+k<physical u.n
  buds : ∀k∈w.cs,bud w k<physical u.n

theorem Fits.ofVault (a : Vault sc u g w) (rank : ∀k∈w.cs,grand u+k<physical u.n)
    (room : 128≤R) (bound : ∀i∈g.axes,i<physical u.n) : Fits u R w :=
  ⟨room,rank,fun _ m=>bound _ (PortChart.Exit.Reopen.budAxis a m)⟩

theorem Fits.high (a : Fits u R w) (b : Alter u.n R x y) :
    ∀j,R+281*physical u.n≤j→y.index j=x.index j :=
  fun _ l=>b.late (by have := a.room;omega) l

#print axioms Face.move
#print axioms Faces.move
#print axioms Fits.ofVault
#print axioms Fits.high

end PortSeat
