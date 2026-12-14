import PortZeroPass

/-! The direct startup needs only the first positive-root pointer and
the number of ordinary pairs. One physical walk recovers both from
the resident tape, without a word-RAM multiply or a high write. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

open StencilPort (header)
open StencilRelink (Buffer)
open PortScanArena (Arena Protected)
open PortBill (physical)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval)
variable {tab : Table} {s : Store F} {row : Bool} {R : Nat}
    {u : Input F P}

open PortRecordBank (top)
open ParityPriceDigits (count)
def baseOps (tab : Table) : List Atom :=
  [.mov 39 97,.dec 39,.lit 40 (header tab+11),.lit 42 0]
def ramp : List Atom :=
  [.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,.dec 39,
   .inc 40,.inc 40,.inc 40,.inc 40,.inc 40,.inc 40,.inc 40,.inc 40,.inc 40,.inc 40,.inc 40,.inc 40,.inc 42]
def hand : List Atom := [.get 41 39,.get 40 40,.mov 39 23,.lit 42 0]
def last : List Atom := [.inc 39,.inc 39,.inc 39,.inc 39,.inc 42]
def gate (tab : Table) := block (baseOps tab) ;;ₚ loop (.le 1 42) (block ramp) ;;ₚ
  block hand ;;ₚ loop (.le 40 42) (block last) ;;ₚ block [.mov 40 23]

theorem Hold.set (h : Hold x y) (ok : 39≤i ∧ i≤42) (k : Nat) :
    Hold x (setI y i k) :=
  ⟨fun j l m=>(set_ne _ _ (by omega)).trans (h.keep j l m),h.val,h.mem,h.res⟩

structure Outward (tab : Table) (x y : Ctrl F P) (i : Nat) : Prop extends Hold x y where
  run : y.index 42=i
  rootAt : y.index 39=x.index 97-1-18*i
  metadata : y.index 40=header tab+11+12*i

structure Inward (u : Input F P) (R : Nat) (x y : Ctrl F P) (i : Nat) : Prop extends Hold x y where
  run : y.index 42=i
  loaded : y.index 41=x.index (top R u.n-1)
  pairs : y.index 40=count u
  edge : y.index 39=x.index 23+4*i

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}
theorem startAt (sc : Scalars P) (tab : Table) (x : Ctrl F P) :
    Outward tab x (after sc x (baseOps tab)) 0 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  simp only [baseOps,after,act]
  repeat' apply Hold.set (ok:=by decide)
  exact .id _

theorem Outward.rise (sc : Scalars P) (h : Outward tab x y i) :
    Outward tab x (after sc y ramp) (i+1) := by
  refine ⟨?_,congrArg Nat.succ h.run,?_,?_⟩
  · simp only [ramp,after,act]
    repeat' apply Hold.set (ok:=by decide)
    exact h.toHold
  · change y.index 39-1-1-1-1-1-1-1-1-1-1-1-1-1-1-1-1-1-1=_
    rw [h.rootAt];omega
  change y.index 40+12=_
  rw [h.metadata];omega

theorem Outward.readSlots (sc : Scalars P) (h : Outward tab x y (64*u.n))
    (floor : x.index 97=R+24*(64*u.n)) (lo : 101≤R) (wide : 128≤header tab)
    (pairs : x.index (archive tab u.n+1)=count u) :
    Inward u R x (after sc y hand) 0 := by
  have lr : y.index 39=top R u.n-1 := by rw [h.rootAt,floor];unfold top;omega
  have a : y.index 40=archive tab u.n+1 := by rw [h.metadata];unfold archive;omega
  have high : 100≤archive tab u.n+1 := by unfold archive;omega
  have m : y.index 40≠41 := by omega
  refine ⟨?_,rfl,?_,?_,?_⟩
  · simp only [hand,after,act]
    repeat' apply Hold.set (ok:=by decide)
    exact h.toHold
  · change y.index (y.index 39)=_
    rw [lr,h.above (show 100≤top R u.n-1 by unfold top;omega)]
  · change (setI y 41 (y.index (y.index 39))).index (y.index 40)=_
    rw [set_ne _ _ m,a,h.above high,pairs]
  exact h.keep 23 (by unfold fixed;decide) (by decide)

theorem Inward.rise (sc : Scalars P) (h : Inward u R x y i) :
    Inward u R x (after sc y last) (i+1) := by
  refine ⟨?_,congrArg Nat.succ h.run,h.loaded,h.pairs,?_⟩
  · simp only [last,after,act]
    repeat' apply Hold.set (ok:=by decide)
    exact h.toHold
  change y.index 39+4=_
  rw [h.edge];omega

variable [DecidableEq F] [DecidableLE P]
theorem locate (sc : Scalars P) (dim : x.index 1=64*u.n) (floor : x.index 97=R+24*(64*u.n))
    (lo : 101≤R) (wide : 128≤header tab) (pairs : x.index (archive tab u.n+1)=count u)
    (small : count u≤u.n) :
    ∃ z, Runs sc u (gate tab) x z (40*(64*u.n)+11) ∧ Hold x z ∧
      z.index 41=x.index (top R u.n-1) ∧ z.index 40=x.index 23 ∧
      z.index 39=x.index 23+4*count u := by
  obtain ⟨v,r,h⟩ := iterate (sc:=sc) (u:=u) (n:=64*u.n) (d:=.le 1 42) (body:=block ramp)
    (k:=31) (fun a y=>Outward tab x y a) (startAt sc tab x)
    (fun a m z h=>⟨by rw [test,h.run,h.keep 1 (by unfold fixed;decide) (by decide),dim];omega,
      _,straight sc u z ramp,h.rise sc⟩)
    (fun _ h=>by rw [test,h.run,h.keep 1 (by unfold fixed;decide) (by decide),dim];omega)
  obtain ⟨w,q,k⟩ := iterate (sc:=sc) (u:=u) (n:=count u) (d:=.le 40 42)
    (body:=block last) (k:=5) (fun a y=>Inward u R x y a)
    (h.readSlots sc floor lo wide pairs)
    (fun a m z h=>⟨by rw [test,h.run,h.pairs];omega,_,straight sc u z last,h.rise sc⟩)
    (fun _ h=>by rw [test,h.run,h.pairs];omega)
  refine ⟨_,((straight sc u x (baseOps tab)).seq (r.seq ((straight sc u v hand).seq
    (q.seq (straight sc u w [.mov 40 23]))))).mono ?_,k.toHold.set (i:=40) (by decide) _,
    k.loaded,k.keep 23 (by unfold fixed;decide) (by decide),k.edge⟩
  change 4+(((64*u.n)*33+1)+(4+((count u*7+1)+1)))≤_
  omega

#print axioms locate
end PortZero
