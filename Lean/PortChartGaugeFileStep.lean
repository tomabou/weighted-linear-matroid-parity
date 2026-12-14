import PortChartGaugeFileIssue

/-! One full physical card update including the three variable-size address traversals, q relocation, mask relocation and both headers. All masks are evaluated before later cleanup can recycle their source. -/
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
def simple (i : Nat) := i<10 ∨ i=24 ∨ 27≤i ∧ i≤29 ∨ 49≤i
def walk := block [.inc 22,.inc 22,.mov 25 38] ;;ₚ Replay.many 10 7
def one := (unpack ;;ₚ issue) ;;ₚ walk

structure Frame (x y : Ctrl F P) (S F₀ M N d : Nat) : Prop where
  keep : ∀i,simple i → i<S ∨ S+8*d≤i → i<F₀ ∨ F₀+4*d≤i → i<M ∨ M+N*d≤i → y.index i=x.index i
  val : ∀i,i<S ∨ S+8*d≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem Saved.move (f : Saved x N S M T U v₀ k o)
    (cell : ∀i,S≤i → i<S+8 → y.index i=x.index i)
    (mask : ∀i,M≤i → i<M+N → y.index i=x.index i)
    (fees : Deck.value y S=Deck.value x S) : Saved y N S M T U v₀ k o :=
  ⟨(cell _ (by omega) (by omega)).trans f.first,(cell _ (by omega) (by omega)).trans f.second,
    (cell _ (by omega) (by omega)).trans f.name,(cell _ (by omega) (by omega)).trans f.mask,
    (cell _ (by omega) (by omega)).trans f.history,(cell _ (by omega) (by omega)).trans f.vertex,
    (cell _ (by omega) (by omega)).trans f.left,(cell _ (by omega) (by omega)).trans f.right,
    fees.trans f.fee,fun _ i=>(mask _ (by omega) (by omega)).trans (f.bits _ i)⟩

theorem Pin.move (f : Pin x S F₀ T U v₀ k)
    (cell : ∀i,F₀≤i → i<F₀+4 → y.index i=x.index i)
    (ref : y.index (slot T (v₀.link k).1)=x.index (slot T (v₀.link k).1)) :
    Pin y S F₀ T U v₀ k :=
  ⟨(cell _ (by omega) (by omega)).trans f.price,
    (cell _ (by omega) (by omega)).trans (f.owner.trans ref.symm),
    (cell _ (by omega) (by omega)).trans f.left,(cell _ (by omega) (by omega)).trans f.right⟩


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem advanceRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃y,Runs sc u walk x y 10 ∧ y.index 10=x.index 10+7 ∧ y.index 22=x.index 22+2 ∧
      y.index 25=x.index 38 ∧
      (∀i,i≠10 → i≠22 → i≠25 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let v:=after sc x [.inc 22,.inc 22,.mov 25 38]
  have a : Runs sc u (block [.inc 22,.inc 22,.mov 25 38]) x v 3:=straight sc u x _
  refine ⟨_,a.seq (Replay.manyRun sc u v 10 7),rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  intro i p q r
  rw [set_ne _ _ p]
  simp only [v,after,act]
  repeat rw [set_ne _ _ (by omega)]

theorem oneRun (sc : Scalars P) (u : Input F P)
    (p : Control x N J D E S M F₀ T U) (h : SealAt x N J D A v₀ k o)
    (l : (v₀.link k).1<N) (r : (v₀.link k).2<N)
    (bot : 49≤T) (high : T+2*N≤S) (room : S+8≤F₀) (top : F₀+4≤M)
    (wall : M+N≤J) (mid : J≤D) (low : M+N≤A) :
    ∃y,Runs sc u one x y (24*N+74) ∧ Frame x y S F₀ M N 1 ∧
      Control y N (J+7) (D+2) E (S+8) (M+N) (F₀+4) T U ∧
      Saved y N S M T U v₀ k o ∧ Pin y S F₀ T U v₀ k := by
  obtain ⟨m,d,a,g⟩:=unpackRun sc u p h (by omega) (by omega) l r (by omega) (by omega) low
  have c:=g.ctrl p (by omega)
  obtain ⟨z,b,v⟩:=issueRun sc u a c.dest c.deck c.mask g.price g.bits bot l high room top
  obtain ⟨y,e,t,j,next,f,val,field,res⟩:=advanceRun sc u z
  have ok (i : Nat) (q : i<23 ∨ 24≤i ∧ i≤25 ∨ 27≤i ∧ i<33 ∨ 33<i)
      (k : i<49) : z.index i=m.index i:=v.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have keep (i : Nat) (s : simple i) (p : i<S ∨ S+8≤i)
      (q : i<F₀ ∨ F₀+4≤i) (e : i<M ∨ M+N≤i) : y.index i=x.index i := by
    unfold simple at s
    exact (f _ (by omega) (by omega) (by omega)).trans
      ((v.keep _ (by omega) (by omega) (by omega) p q).trans (g.keep _ (by omega) e))
  have back (i : Nat) (s : simple i) (h : i<49) :=keep i s (by omega) (by omega) (by omega)
  refine ⟨y,((d.seq b).seq e).mono (by omega),
    ⟨?_,?_,field.trans (v.field.trans g.field),res.trans (v.res.trans g.res)⟩,
    ⟨(back _ (by unfold simple;decide) (by decide)).trans p.dim,?_,?_,
      (f _ (by decide) (by decide) (by decide)).trans v.slot,
      (back _ (by unfold simple;decide) (by decide)).trans p.halt,?_,
      (f _ (by decide) (by decide) (by decide)).trans v.deck,
      (back _ (by unfold simple;decide) (by decide)).trans p.role,
      (back _ (by unfold simple;decide) (by decide)).trans p.mode,
      (back _ (by unfold simple;decide) (by decide)).trans p.mark⟩,
    v.saved.move (fun _ _ _=>f _ (by omega) (by omega) (by omega))
      (fun _ _ _=>f _ (by omega) (by omega) (by omega)) (by rw [Deck.value,val];rfl),
    v.pin.move (fun _ _ _=>f _ (by omega) (by omega) (by omega)) ?_⟩
  · intro i a p q e
    rw [Nat.mul_one] at e
    exact keep _ a p q e
  · intro i e
    rw [val,v.val,g.val _ (by omega)]
  · rw [t,ok _ (by decide) (by decide),c.card]
  · rw [j,ok _ (by decide) (by decide),c.prior]
  · rw [next,ok _ (by decide) (by decide),g.after]
  unfold slot
  apply f <;>omega

#print axioms oneRun

end Files
end Yard
end Trim
end PortGauge
