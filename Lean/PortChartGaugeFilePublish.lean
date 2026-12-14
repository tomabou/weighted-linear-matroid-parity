import PortChartGaugeFilePlan

/-! A reusable fixed-width indirect store. A simple footprint rather than unfolded opcode terms supports the eight-word persistent records and the live four-word descriptors. -/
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

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

open PeelArray (Block)

def push (d : Nat) : List Nat→Cmd
  | []=>skip
  | i::is=>block [.save d i,.inc d] ;;ₚ push d is

structure Emitted (x y : Ctrl F P) (d S : Nat) (as : List Nat) : Prop where
  data : Block y.index S (as.map x.index)
  cursor : y.index d=S+as.length
  keep : ∀i,i≠d → i<S ∨ S+as.length≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem pushRun (sc : Scalars P) (u : Input F P) (as : List Nat)
    (lo : 49≤S) (hi : d<49) (regs : ∀i∈as,i≠d ∧ i<49) (dst : x.index d=S) :
    ∃y,Runs sc u (push d as) x y (2*as.length) ∧ Emitted x y d S as := by
  induction as generalizing S x with
  | nil=>exact ⟨x,(Runs.skip _ _ _).mono (by simp),trivial,by simpa using dst,
    fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | cons i is ih=>
    let z:=setI (setI x S (x.index i)) d (S+1)
    have p : Runs sc u (block [.save d i,.inc d]) x z 2 := by
      have h : after sc x [.save d i,.inc d]=z := by
        simp only [after,act,dst]
        rw [set_ne _ _ (by omega),dst]
      rw [←h]
      exact straight sc u x _
    have kept (j : Nat) (g : j≠d) (h : j≠S) : z.index j=x.index j := by
      unfold z
      rw [set_ne _ _ g,set_ne _ _ h]
    have r : ∀j∈is,j≠d ∧ j<49:=fun j l=>regs j (List.mem_cons_of_mem _ l)
    obtain ⟨y,q,f⟩:=ih (S:=S+1) (x:=z) (by omega) r (set_eq _ _ _)
    have eq : is.map z.index=is.map x.index:=by
      apply List.map_congr_left
      intro j l
      have a:=r _ l
      exact kept _ a.1 (by omega)
    refine ⟨y,(p.seq q).mono (by rw [List.length_cons];omega),?_,?_,?_,f.field,f.val,f.res⟩
    · rw [List.map_cons,←eq]
      refine ⟨?_,f.data⟩
      rw [f.keep _ (by omega) (by omega)]
      unfold z
      rw [set_ne _ _ (by omega),set_eq]
    · rw [f.cursor,List.length_cons];omega
    intro j h g
    rw [List.length_cons] at g
    exact (f.keep _ h (by omega)).trans (kept _ h (by omega))

open Ink (bill billOps Credited)
theorem reverseBill (sc : Scalars P) (u : Input F P)
    (src : x.index 10=Q) (dst : x.index 23=J) (lower : J+2≤Q) :
    ∃y,Runs sc u Ink.bill x y 8 ∧ Credited x y Q J := by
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

#print axioms pushRun
#print axioms reverseBill

end Files
end Yard
end Trim
end PortGauge
