import PortChartGaugeFileMask

/-! Four-word descriptors and eight-word physical slots are emitted from the same decoded record. In particular descriptor+1 is the *current owner pointer*, not an orientation bit or raw block ID. -/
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

variable {o : Nat}
def dWords : List Nat:=[23,33,31,32]
def sWords : List Nat:=[20,21,15,25,19,30,31,32]
def issue := (block [.get 33 30] ;;ₚ push 26 dWords) ;;ₚ push 23 sWords

structure Pin (x : Ctrl F P) (S F₀ T U : Nat) (w : Books P) (k : Nat) : Prop where
  price : x.index F₀=S
  owner : x.index (F₀+1)=x.index (slot T (w.link k).1)
  left : x.index (F₀+2)=U+(w.link k).1
  right : x.index (F₀+3)=U+(w.link k).2

structure Marked (x y : Ctrl F P) (N S F₀ M T U : Nat) (w : Books P) (k o : Nat) : Prop where
  keep : ∀i,i≠33 → i≠26 → i≠23 → i<S ∨ S+8≤i → i<F₀ ∨ F₀+4≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  slot : y.index 23=S+8
  deck : y.index 26=F₀+4
  saved : Saved y N S M T U w k o
  pin : Pin y S F₀ T U w k


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem issueRun (sc : Scalars P) (u : Input F P)
    (q : Named x A T U v₀ k o) (src : x.index 23=S) (fst : x.index 26=F₀)
    (mp : x.index 25=M) (bill : Deck.value x S=v₀.q k)
    (bits : ∀i<N,x.index (M+i)=(v₀.sets k i).toNat)
    (bot : 49≤T) (left : (v₀.link k).1<N) (high : T+2*N≤S) (room : S+8≤F₀) (top : F₀+4≤M) :
    ∃y,Runs sc u issue x y 25 ∧ Marked x y N S F₀ M T U v₀ k o := by
  let v:=setI x 33 (x.index (x.index 30))
  have p : Runs sc u (block [.get 33 30]) x v 1:=straight sc u x _
  obtain ⟨z,g,f⟩:=pushRun sc u dWords (by omega : 49≤F₀) (by decide : 26<49)
    (by simp [dWords]) (show v.index 26=F₀ from fst)
  obtain ⟨y,h,b⟩:=pushRun sc u sWords (by omega : 49≤S) (by decide : 23<49)
    (by simp [sWords]) ((f.keep 23 (by decide) (by omega)).trans (show v.index 23=S from src))
  have dLen : dWords.length=4:=rfl
  have sLen : sWords.length=8:=rfl
  have low (i : Nat) (l : i<49) (t : i≠26) (e : i≠33) : z.index i=x.index i :=
    (f.keep _ t (by omega)).trans (set_ne _ _ e)
  have keep (i : Nat) (a : i≠33) (d : i≠26) (c : i≠23) (w : i<S ∨ S+8≤i)
      (r : i<F₀ ∨ F₀+4≤i) : y.index i=x.index i :=
    (b.keep _ c (by omega)).trans ((f.keep _ d (by omega)).trans (set_ne _ _ a))
  have dRead : PeelArray.Block y.index F₀ [S,x.index (slot T (v₀.link k).1),
      U+(v₀.link k).1,U+(v₀.link k).2] := by
    have zRead := f.data.copy (b:=y.index) (fun _ g _=>b.keep _ (by omega) (by omega))
    change PeelArray.Block y.index F₀ [x.index 23,x.index (x.index 30),x.index 31,x.index 32] at zRead
    rw [q.vertex,q.role₁,q.role₂,src] at zRead
    exact zRead
  have sRead := b.data
  change PeelArray.Block y.index S [z.index 20,z.index 21,z.index 15,z.index 25,z.index 19,
      z.index 30,z.index 31,z.index 32] at sRead
  simp only [low 20 (by decide) (by decide) (by decide),low 21 (by decide) (by decide) (by decide),
    low 15 (by decide) (by decide) (by decide),low 25 (by decide) (by decide) (by decide),
    low 19 (by decide) (by decide) (by decide),low 30 (by decide) (by decide) (by decide),
    low 31 (by decide) (by decide) (by decide),low 32 (by decide) (by decide) (by decide),
    q.left,q.right,q.key,mp,q.prior,q.vertex,q.role₁,q.role₂] at sRead
  have cursor : y.index 26=F₀+4:=(b.keep _ (by decide) (by omega)).trans f.cursor
  have values : y.value=x.value:=b.val.trans f.val
  refine ⟨y,(p.seq g).seq h,⟨keep,b.field.trans f.field,values,b.res.trans f.res,b.cursor,cursor,
    ⟨sRead.1,sRead.2.1,sRead.2.2.1,sRead.2.2.2.1,sRead.2.2.2.2.1,sRead.2.2.2.2.2.1,
      sRead.2.2.2.2.2.2.1,sRead.2.2.2.2.2.2.2.1,by rw [Deck.value,values];exact bill,
      fun _ e=>(keep _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (bits _ e)⟩,
    ⟨dRead.1,?_,dRead.2.2.1,dRead.2.2.2.1⟩⟩⟩
  rw [dRead.2.1]
  symm
  unfold slot
  apply keep <;>omega

#print axioms issueRun

end Files
end Yard
end Trim
end PortGauge
