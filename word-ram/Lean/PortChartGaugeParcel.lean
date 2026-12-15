import PortChartGaugeFaceStep

/-! Raw cut records and the four holes filled in place. A card's raw price and pointer to its original mask survive compilation. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Form
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

open PortChart.Exit (Books)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
variable {w : Books P} {ks : List Nat}

structure Parcel (x : Ctrl F P) (N S E A : Nat) (w : Books P) (J k : Nat) : Prop where
  base : Cache.Raw x N S J w k
  pivot : x.index J=tip w k
  mode : x.index (J+2)=(rotate w k).toNat
  first : E≤x.index (J+3)
  last : x.index (J+3)+N≤A

def Booklet (x : Ctrl F P) (N S E A : Nat) (w : Books P) : Nat→List Nat→Prop
  | _,[] => True
  | J,k::ks => Parcel x N S E A w J k ∧ Booklet x N S E A w (J+7) ks

structure Partial (x : Ctrl F P) (N S E A : Nat) (w : Books P) (J k M T C L : Nat) : Prop where
  base : Parcel x N S E A w J k
  target : x.index (J+1)=upper S (tip w k)
  begin : x.index (J+4)=sideBegin (rotate w k) T C
  last : x.index (J+5)=sideEnd (rotate w k) C L
  temp : x.index (J+6)=M

def Typed (x : Ctrl F P) (N S E A : Nat) (w : Books P) (M T C L : Nat) : Nat→List Nat→Prop
  | _,[] => True
  | J,k::ks => Partial x N S E A w J k M T C L ∧ Typed x N S E A w M T C L (J+7) ks

theorem Parcel.move (a : Parcel x N S E A w J k) (p : Patch x y U V) (hi : V≤E)
    (tip : y.index J=tip w k) (rev : y.index (J+2)=(rotate w k).toNat)
    (ptr : y.index (J+3)=x.index (J+3)) : Parcel y N S E A w J k := by
  have z := a.base.addr
  have m := a.first
  refine ⟨⟨a.base.low,a.base.top,?_,by rw [ptr];exact z,?_⟩,tip,rev,by rw [ptr];exact m,
    by rw [ptr];exact a.last⟩
  · rw [←a.base.pay,Deck.value,Deck.value,p.val]
  intro i h
  rw [ptr,p.high (i:=x.index (J+3)+i) (by omega) (by omega)]
  exact a.base.data _ h

theorem Parcel.keep (a : Parcel x N S E A w J k) (p : Patch x y U V)
    (hi : V≤E) (sep : J+7≤U ∨ V≤J) : Parcel y N S E A w J k := by
  have z := a.base.low
  exact a.move p hi ((p.high z (by omega)).trans a.pivot)
    ((p.high (by omega) (by omega)).trans a.mode) (p.high (by omega) (by omega))

theorem Partial.keep (a : Partial x N S E A w J k M T C L) (p : Patch x y U V)
    (hi : V≤E) (sep : J+7≤U ∨ V≤J) : Partial y N S E A w J k M T C L := by
  have z := a.base.base.low
  have f (i : Nat) (m : i<7) := p.high (i:=J+i) (by omega) (by omega)
  exact ⟨a.base.keep p hi sep,(f 1 (by decide)).trans a.target,(f 4 (by decide)).trans a.begin,
    (f 5 (by decide)).trans a.last,(f 6 (by decide)).trans a.temp⟩

theorem Booklet.keep (a : Booklet x N S E A w J ks) (p : Patch x y U V)
    (hi : V≤E) (sep : J+7*ks.length≤U ∨ V≤J) : Booklet y N S E A w J ks := by
  induction ks generalizing J with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at sep
    exact ⟨a.1.keep p hi (by omega),ih a.2 (by omega)⟩

theorem Booklet.pair (a : Booklet x N S E A w J (xs++ys)) :
    Booklet x N S E A w J xs ∧ Booklet x N S E A w (J+7*xs.length) ys := by
  induction xs generalizing J with
  | nil => exact ⟨trivial,by simpa using a⟩
  | cons i xs ih =>
    obtain ⟨h,g⟩ := ih a.2
    exact ⟨⟨a.1,h⟩,by rw [List.length_cons,show J+7*(xs.length+1)=J+7+7*xs.length by omega];exact g⟩

theorem Booklet.ledger (a : Booklet x N S E A w J xs) (b : Cache.Ledger x N S w (J+7*xs.length) ys) :
    Cache.Ledger x N S w J (xs++ys) := by
  induction xs generalizing J with
  | nil => simpa using b
  | cons i xs ih =>
    rw [List.length_cons,show J+7*(xs.length+1)=J+7+7*xs.length by omega] at b
    exact ⟨a.1.base,ih a.2 b⟩

theorem Typed.ledger (a : Typed x N S E A w M T C L J ks) : Cache.Ledger x N S w J ks := by
  induction ks generalizing J with
  | nil => trivial
  | cons k ks ih => exact ⟨a.1.base.base,ih a.2⟩

#print axioms Partial.keep
#print axioms Booklet.ledger
end Form
end PortGauge

