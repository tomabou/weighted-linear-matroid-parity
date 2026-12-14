import PortChartGaugeYardStroke

/-! One positive archiving decision: register the two old links, copy the price, place the pointer, publish a stripe of N actual source bits, then advance both heads. -/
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

def ahead : List Atom := [.inc 23,.inc 23,.inc 23,.inc 23,.inc 23,.inc 23,.inc 23,.inc 30]
def transfer := block [.mov 37 15,.lit 39 0] ;;ₚ trip true
def convert := ((note ;;ₚ invoice) ;;ₚ transfer) ;;ₚ block ahead

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem transferRun (sc : Scalars P) (u : Input F P)
    (dim : x.index 1=N) (mp : x.index 15=M) (dst : x.index 38=D)
    (sep : 49≤M) (room : M+N≤D) :
    ∃ y,Runs sc u transfer x y (N*7+3) ∧ y.index 38=D+N ∧
      (∀i<N,y.index (D+i)=x.index (M+i)) ∧
      (∀i,i<37 ∨ 40<i → i<D ∨ D+N≤i → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let v:=setI (setI x 37 (x.index 15)) 39 0
  have p : Runs sc u (block [.mov 37 15,.lit 39 0]) x v 2:=straight sc u x _
  obtain ⟨y,b,f⟩:=tripRun (x:=v) sc u true sep room dim mp dst rfl
  refine ⟨y,(p.seq b).mono (by omega),f.dst,?_,?_,f.val,f.field,f.res⟩
  · intro i h
    rw [f.data _ h]
    change v.index (M+i)=_
    unfold v
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  intro i h d
  rw [f.keep _ h d]
  unfold v
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]

theorem convertRun (sc : Scalars P) (u : Input F P)
    (v : Source x w₀ T N n H₀ k Q M) (a : Loaded x w₀ k Q M)
    (dim : x.index 1=N) (ptr : x.index 21=O) (dst : x.index 23=J) (mask : x.index 38=D)
    (low : 49≤O) (start : T≤O) (sep : O+N≤J) (room : J+7≤D) :
    ∃y,Runs sc u convert x y (12*N+32) ∧ Part x y w₀ N n O J D [k] ∧ y.index 36=x.index 36 := by
  have q:=v.high
  have l:=v.left
  have m:=v.right
  have sz:=v.valid
  obtain ⟨z,p,h⟩:=noteRun sc u a ptr low
  have small (i : Nat) (hi : i<49) (g : i≠11) (d : i≠41) : z.index i=x.index i :=
    h.keep _ g d (by omega)
  obtain ⟨r,b,f⟩:=invoiceRun sc u
    ((small 10 (by decide) (by decide) (by decide)).trans a.slot)
    ((small 23 (by decide) (by decide) (by decide)).trans dst) (by omega) (by omega)
    ((small 14 (by decide) (by decide) (by decide)).trans a.name)
    ((small 38 (by decide) (by decide) (by decide)).trans mask)
  have mid (i : Nat) (hi : i≤40) (g : i≠11) : r.index i=x.index i :=
    (f.keep _ (by omega) (by omega)).trans (small _ (by omega) g (by omega))
  obtain ⟨w,b₂,stop,data,hold,fees,field,res⟩:=transferRun sc u
    ((mid 1 (by decide) (by decide)).trans dim) ((mid 15 (by decide) (by decide)).trans a.ptr)
    ((mid 38 (by decide) (by decide)).trans mask) l (by omega)
  let y:=after sc w ahead
  have keep (i : Nat) (g : i≠23) (s : i≠30) : y.index i=w.index i := by
    simp only [y,ahead,after,act]
    repeat rw [set_ne _ _ (by omega)]
  have common (i : Nat) (g : i≤36) (s : i≠11) : w.index i=x.index i :=
    (hold _ (by omega) (by omega)).trans (mid _ (by omega) s)
  have bill : Deck.value y J=w₀.q k := by
    change Deck.value w J=_
    rw [Deck.value,fees]
    exact f.fee.trans (by rw [Deck.value,h.val];exact v.due)
  have hAhead : ahead.length=8:=rfl
  refine ⟨y,(((p.seq b).seq b₂).seq (straight sc u w ahead)).mono (by omega),
    ⟨⟨?_,?_,field.trans (f.field.trans h.field),res.trans (f.res.trans h.res),
      ?_,⟨⟨?_,?_,?_,sz⟩,trivial⟩,⟨bill,trivial⟩⟩,?_,?_,?_⟩,
    (keep _ (by decide) (by decide)).trans (common _ (by decide) (by decide))⟩
  · intro i c e g s
    rw [List.length_singleton,Nat.mul_one] at g s
    unfold cold at c
    exact (keep _ (by omega) (by omega)).trans ((hold _ (by omega) s).trans
      ((f.keep _ (by omega) g).trans (h.keep _ (by omega) (by omega) (by omega))))
  · intro i hi
    rw [List.length_singleton,Nat.mul_one] at hi
    change w.value i=_
    rw [fees,f.val _ (by omega),h.val]
  · intro i hi
    have e : pair y O i=pair z O i:=pairMove (N:=N)
      (fun _ _ _=>(keep _ (by omega) (by omega)).trans ((hold _ (by omega) (by omega)).trans
        (f.keep _ (by omega) (by omega)))) hi
    rw [e,h.pairAt]
    by_cases c : i=k <;>simp [c]
  · exact (keep _ (by omega) (by omega)).trans ((hold _ (by omega) (by omega)).trans f.name)
  · exact (keep _ (by omega) (by omega)).trans ((hold _ (by omega) (by omega)).trans f.ptr)
  · intro i hi
    exact (keep _ (by omega) (by omega)).trans ((data _ hi).trans
      ((f.keep _ (by omega) (by omega)).trans
        ((h.keep _ (by omega) (by omega) (by omega)).trans (v.mask _ hi))))
  · have j := (common 23 (by decide) (by decide)).trans dst
    simp [y,ahead,after,act,setI,put,j]
  · rw [keep _ (by decide) (by decide),stop,List.length_singleton,Nat.mul_one]
  simp [y,ahead,after,act,setI,put,common 30 (by decide) (by decide)]

#print axioms convertRun

end Ink

end Yard
end Trim
end PortGauge
