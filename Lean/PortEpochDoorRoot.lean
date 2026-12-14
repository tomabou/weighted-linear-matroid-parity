import PortEpochDoorAfter
/-! Branch on the paid cap cell and recover the raw maximal bud.
No O(1) array address instruction: the unary seek is charged once. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

open PortGauge.Trim.Yard.Files (zeroCell Saved)
open PortOwnerView (View)
open ForestLine.Executable (Frontline Book)
open PortChart.Exit (RoundInvariant)
namespace Bit
variable {old : Frontline F P} {d : Desk F P} {ds : Nat→Option Nat} {δ : Lex P}

variable {M₀ : Nat}

def unpack : List Atom :=
  [.get 12 12,.mov 15 12,.get 13 12,.inc 15,.get 14 15,.inc 15,.inc 15,.get 15 15]
def side := block [.get 15 15] ;;ₚ fork (.le 15 10) (block [.mov 34 13]) (block [.mov 34 14])
def root := (atStep 12 42 41 ;;ₚ block unpack) ;;ₚ (hop 15 13 1 ;;ₚ side)

theorem readSlot (sc : Scalars P) (u : Input F P)
    (atP : x.index 12=p) (cell : x.index p=S)
    (data : Saved x N S M₀ T U w k q) (lo : 128≤S) :
    ∃ y,Runs sc u (block unpack) x y 8 ∧ Print x y [] 11 35 ∧
      y.index 12=S ∧ y.index 13=(w.link k).1 ∧ y.index 14=(w.link k).2 ∧ y.index 15=M₀ := by
  let v:=setI x 12 S
  have first : act sc x (.get 12 12)=v:=by rw [act,atP,cell]
  let b:=setI v 15 S
  have g:b.index S=(w.link k).1:=by
    unfold b v;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),data.first]
  let c:=setI (setI b 13 (b.index S)) 15 (S+1)
  have j:c.index (S+1)=(w.link k).2:=by
    unfold c b v;repeat rw [set_ne _ _ (by omega)]
    exact data.second
  let d:=setI (setI (setI c 14 (c.index (S+1))) 15 (S+2)) 15 (S+3)
  have f:d.index (S+3)=M₀:=by
    unfold d c b v;repeat rw [set_ne _ _ (by omega)]
    exact data.mask
  refine ⟨_,straight sc u x unpack,localsOnly sc x unpack (by decide),?_⟩
  rw [unpack,after,first]
  exact ⟨rfl,g,j,f⟩

theorem sideRun (sc : Scalars P) (u : Input F P) (z : x.index 10=0)
    (l : x.index 13=(w.link k).1) (r : x.index 14=(w.link k).2)
    (b : x.index (x.index 15)=(w.sets k (w.link k).1).toNat) :
    ∃ y,Runs sc u side x y 4 ∧ Print x y [] 11 35 ∧ y.index 34=w.stalk k := by
  let a:=setI x 15 (x.index (x.index 15))
  have go:Runs sc u (block [.get 15 15]) x a 1:=straight sc u _ _
  cases e:w.sets k (w.link k).1 with
  | false =>
    have yes:test a (.le 15 10):=by rw [e] at b;change x.index (x.index 15)≤x.index 10;rw [b,z];decide
    let f:=after sc a [.mov 34 13]
    have m:Print x f [] 11 35:=
      Print.empty ⟨rfl,rfl,fun _ _=>rfl⟩ (fun i h=>by
        unfold f a;simp only [after,act];rw [set_ne _ _ (by omega),set_ne _ _ (by omega)])
    refine ⟨_,(go.seq (Runs.yes yes (straight sc u a [.mov 34 13]) _)).mono (by decide),m,?_⟩
    rw [Books.stalk,e];exact l
  | true =>
    have no:¬test a (.le 15 10):=by rw [e] at b;change ¬x.index (x.index 15)≤x.index 10;rw [b,z];decide
    let f:=after sc a [.mov 34 14]
    have m:Print x f [] 11 35:=
      Print.empty ⟨rfl,rfl,fun _ _=>rfl⟩ (fun i h=>by
        unfold f a;simp only [after,act];rw [set_ne _ _ (by omega),set_ne _ _ (by omega)])
    refine ⟨_,(go.seq (Runs.no no (straight sc u a [.mov 34 14]) _)).mono (by decide),m,?_⟩
    rw [Books.stalk,e];exact r

#print axioms readSlot
#print axioms sideRun
end Bit
end PortEpoch.Physical.Reader
