import PortChartGaugeYardHit
import PortChartGaugeYardStripe

/-! The archive source is a *physical* low pointer and source mask, not a pass-dependent logical oracle. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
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

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}

structure Source (x : Ctrl F P) (w : Books P) (T N n H k Q M : Nat) : Prop where
  base : 49≤H
  endAt : H<T
  atSlot : x.index H=Q
  low : 49≤Q
  high : Q+4≤T
  first : x.index Q=(w.link k).1
  second : x.index (Q+1)=(w.link k).2
  name : x.index (Q+2)=k
  ptr : x.index (Q+3)=M
  left : 49≤M
  right : M+N≤T
  mask : ∀i<N,x.index (M+i)=(w.sets k i).toNat
  due : Deck.value x Q=w.q k
  valid : k+n<N/2

def Items (x : Ctrl F P) (w : Books P) (T N n : Nat) : Nat→List Nat→Prop
  | _,[] => True
  | addr,k::ks => (∃Q M,Source x w T N n addr k Q M) ∧ Items x w T N n (addr+4) ks

theorem Source.move (v : Source x w₀ T N n H₀ k Q M)
    (ix : ∀i,49≤i → i<T → y.index i=x.index i) (val : ∀i,i<T → y.value i=x.value i) :
    Source y w₀ T N n H₀ k Q M := by
  have l:=v.low
  have h:=v.high
  have a:=v.left
  have b:=v.right
  exact ⟨v.base,v.endAt,(ix _ v.base v.endAt).trans v.atSlot,l,h,(ix _ l (by omega)).trans v.first,
    (ix _ (by omega) (by omega)).trans v.second,(ix _ (by omega) (by omega)).trans v.name,
    (ix _ (by omega) (by omega)).trans v.ptr,a,b,
    fun _ o=>(ix _ (by omega) (by omega)).trans (v.mask _ o),
    by rw [Deck.value,val _ (by omega),val _ (by omega)];exact v.due,v.valid⟩

theorem Items.move (v : Items x w₀ T N n H₀ ks)
    (ix : ∀i,49≤i → i<T → y.index i=x.index i) (val : ∀i,i<T → y.value i=x.value i) :
    Items y w₀ T N n H₀ ks := by
  induction ks generalizing H₀ with
  | nil=> trivial
  | cons k ks ih=>
    obtain ⟨q,m,f⟩:=v.1
    exact ⟨⟨q,m,f.move ix val⟩,ih v.2⟩

structure Loaded (x : Ctrl F P) (w : Books P) (k Q M : Nat) : Prop where
  slot : x.index 10=Q
  first : x.index 12=(w.link k).1
  second : x.index 13=(w.link k).2
  name : x.index 14=k
  ptr : x.index 15=M

theorem Loaded.keep (v : Loaded x w₀ k Q M)
    (ix : ∀i,10≤i → i≤15 → i≠11 → y.index i=x.index i) :
    Loaded y w₀ k Q M :=
  ⟨(ix _ (by decide) (by decide) (by decide)).trans v.slot,
    (ix _ (by decide) (by decide) (by decide)).trans v.first,
    (ix _ (by decide) (by decide) (by decide)).trans v.second,
    (ix _ (by decide) (by decide) (by decide)).trans v.name,
    (ix _ (by decide) (by decide) (by decide)).trans v.ptr⟩

def openOps : List Atom := [.get 10 36,.mov 16 10,.get 12 16,.inc 16,.get 13 16,
  .inc 16,.get 14 16,.inc 16,.get 15 16]
def readItem := block openOps
def inspect := readItem ;;ₚ detect

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem readItemRun (sc : Scalars P) (u : Input F P)
    (v : Source x w₀ T N n H₀ k Q M) (addr : x.index 36=H₀) :
    ∃y,Runs sc u readItem x y 9 ∧ Untouched x y 10 16 ∧ Loaded y w₀ k Q M := by
  let y:=after sc x openOps
  have b : Untouched x y 10 16 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i h
    simp only [y,after,act,openOps]
    repeat rw [set_ne _ _ (by omega)]
  have f := v.low
  refine ⟨y,straight sc u x openOps,b,?_⟩
  constructor <;> simp [y,openOps,after,act,setI,put,addr,v.atSlot,v.first,v.second,v.name,v.ptr,
    show Q≠10 by omega,show Q≠16 by omega,show Q+1≠10 by omega,show Q+1≠16 by omega,
    show Q+1≠12 by omega,show Q+2≠10 by omega,show Q+2≠12 by omega,show Q+2≠13 by omega,
    show Q+2≠16 by omega,show Q+3≠10 by omega,show Q+3≠12 by omega,show Q+3≠13 by omega,
    show Q+3≠14 by omega,show Q+3≠16 by omega]

theorem inspectRun (sc : Scalars P) (u : Input F P)
    (v : Source x w₀ T N n H₀ k Q M) (addr : x.index 36=H₀)
    (g : Raw x Y ys) (lo : 49≤Y) (cur : x.index 28=Y) (last : x.index 20=Y+ys.length) :
    ∃y,Runs sc u inspect x y (7*ys.length+13) ∧ Untouched x y 10 19 ∧ Loaded y w₀ k Q M ∧
      (test y (.le 19 12) ↔ (w₀.link k).1∈ys) := by
  obtain ⟨z,p,f,a⟩:=readItemRun sc u v addr
  obtain ⟨y,b,h,d⟩:=detectRun sc u (rawMove g (fun _ l _=>f.same _ (by omega))) lo a.first
    ((f.same _ (by decide)).trans cur) ((f.same _ (by decide)).trans last)
  exact ⟨y,(p.seq b).mono (by omega),
    ⟨fun _ l=>(h.same _ (by omega)).trans (f.same _ (by omega)),
      h.field.trans f.field,h.val.trans f.val,h.res.trans f.res⟩,a.keep (fun _ _ _ _=>h.same _ (by omega)),d⟩

#print axioms inspectRun

end Ink

end Yard
end Trim
end PortGauge
