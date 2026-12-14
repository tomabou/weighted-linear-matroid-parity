import PortChartGaugeYardSource

/-! Writing a saved gate price uses two ordered price-word copies, not input callbacks. -/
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

def billOps : List Atom :=
  [.mov 43 10,.mov 44 23,.subW (.ptr 44) (.ptr 43) (.ptr 43),
    .addW (.ptr 44) (.ptr 44) (.ptr 43),.inc 43,.inc 44,
    .subW (.ptr 44) (.ptr 43) (.ptr 43),.addW (.ptr 44) (.ptr 44) (.ptr 43)]
def bill := block billOps

def titleOps : List Atom := [.save 23 14,.mov 42 23,.inc 42,.inc 42,.inc 42,.save 42 38]
def title := block titleOps
def invoice := bill ;;ₚ title

structure Credited (x y : Ctrl F P) (Q J : Nat) : Prop where
  keep : ∀i,i<43 ∨ 44<i → y.index i=x.index i
  fee : Deck.value y J=Deck.value x Q
  val : ∀i,i<J ∨ J+2≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

structure Bill (x y : Ctrl F P) (Q J D k : Nat) : Prop where
  keep : ∀i,i<42 ∨ 44<i → i<J ∨ J+7≤i → y.index i=x.index i
  name : y.index J=k
  ptr : y.index (J+3)=D
  fee : Deck.value y J=Deck.value x Q
  val : ∀i,i<J ∨ J+2≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem billRun (sc : Scalars P) (u : Input F P)
    (src : x.index 10=Q) (dst : x.index 23=J) (lower : Q+2≤J) :
    ∃y,Runs sc u bill x y 8 ∧ Credited x y Q J := by
  let y:=after sc x billOps
  refine ⟨y,straight sc u x billOps,?_,?_,?_,rfl,rfl⟩
  · intro i h
    simp only [y,billOps,after,act,setV]
    repeat rw [set_ne _ _ (by omega)]
  · simp [Deck.value,y,billOps,after,act,setI,setV,put,Adr.atReg,src,dst,
      show Q≠J by omega,show Q+1≠J by omega]
    grind only
  intro i h
  simp [y,billOps,after,act,setI,setV,put,Adr.atReg,dst,show i≠J by omega,show i≠J+1 by omega]

theorem invoiceRun (sc : Scalars P) (u : Input F P)
    (src : x.index 10=Q) (dst : x.index 23=J) (lower : Q+2≤J) (hi : 49≤J)
    (label : x.index 14=k) (ptr : x.index 38=D) :
    ∃y,Runs sc u invoice x y 14 ∧ Bill x y Q J D k := by
  obtain ⟨z,p,f⟩:=billRun sc u src dst lower
  let y:=after sc z titleOps
  have a := (f.keep _ (by decide)).trans dst
  have b := (f.keep _ (by decide)).trans label
  have c := (f.keep _ (by decide)).trans ptr
  refine ⟨y,p.seq (straight sc u z titleOps),?_,?_,?_,f.fee,f.val,f.field,f.res⟩
  · intro i h l
    simp [y,titleOps,after,act,setI,put,a,show i≠42 by omega,show i≠J by omega,
      show i≠J+3 by omega,show 23≠J by omega,f.keep i (by omega)]
  · simp [y,titleOps,after,act,setI,put,a,b,show 23≠J by omega,show J≠42 by omega,show J≠J+3 by omega]
  simp [y,titleOps,after,act,setI,put,a,c,show 23≠J by omega,show 38≠J by omega]

#print axioms invoiceRun

end Ink

end Yard
end Trim
end PortGauge
