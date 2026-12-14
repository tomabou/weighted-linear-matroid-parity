import PortChartGaugeFileAddress
import PortChartGaugeFilePublish

/-! The masks cross from high freshening scratch back into the fixed epoch vault, so the live strip never aliases next epoch’s scratch. Original labels and q sign are carried separately. -/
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
def carry := (Ink.bill ;;ₚ block [.mov 37 14,.mov 38 25,.lit 39 0]) ;;ₚ Deck.copy
def unpack := indexItem ;;ₚ carry

structure Carried (x y : Ctrl F P) (N S M : Nat) (w : Books P) (k : Nat) : Prop where
  keep : ∀i,i≤10 ∨ 22≤i ∧ i≤29 ∨ 44<i → i<M ∨ M+N≤i → y.index i=x.index i
  field : y.field=x.field
  res : y.result=x.result
  price : Deck.value y S=w.q k
  val : ∀ i,i<S ∨ S+2≤i → y.value i=x.value i
  bits : ∀i<N,y.index (M+i)=(w.sets k i).toNat
  after : y.index 38=M+N

theorem Named.keep (a : Named x A T U v₀ k o) (b : ∀i,14≤i → i≤32 → y.index i=x.index i) :
    Named y A T U v₀ k o :=
  ⟨a.toSeen.keep (fun _ _ _=>b _ (by omega) (by omega)),(b _ (by decide) (by decide)).trans a.vertex,
    (b _ (by decide) (by decide)).trans a.role₁,(b _ (by decide) (by decide)).trans a.role₂⟩

theorem Carried.ctrl (a : Carried x y N S M v₀ k) (b : Control x N J D E S M F₀ T U)
    (lo : 49≤M) : Control y N J D E S M F₀ T U :=
  b.keep (fun _ h=>a.keep _ (by omega) (by omega))


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


theorem unpackRun (sc : Scalars P) (u : Input F P)
    (p : Control x N J D E S M F₀ T U) (h : SealAt x N J D A v₀ k o) (lo : 49≤J) (high : 49≤D)
    (l : (v₀.link k).1<N) (r : (v₀.link k).2<N) (src : S+2≤J)
    (safe : 49≤M) (sep : M+N≤A) :
    ∃y,Runs sc u unpack x y (24*N+39) ∧
      Named y A T U v₀ k o ∧ Carried x y N S M v₀ k := by
  obtain ⟨z,q,f,named⟩:=indexRun sc u p h lo high l r
  obtain ⟨v,pay,c⟩:=reverseBill sc u ((f.keep 10 (by decide)).trans p.card)
    ((f.keep 23 (by decide)).trans p.dest) src
  let m:=after sc v [.mov 37 14,.mov 38 25,.lit 39 0]
  have a : Runs sc u (block [.mov 37 14,.mov 38 25,.lit 39 0]) v m 3:=straight sc u v _
  have fix (i : Nat) (g : i<37 ∨ 44<i) : m.index i=z.index i:=by
    unfold m
    simp only [after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact c.keep i (by omega)
  have keep (i : Nat) (g : i≤10 ∨ 22≤i ∧ i≤29 ∨ 44<i) : m.index i=x.index i :=
    (fix _ (by omega)).trans (f.keep _ (by omega))
  have ready : Deck.Source M N A (v₀.sets k) false m :=
    ⟨safe,sep,(keep _ (by decide)).trans p.dim,(keep _ (by decide)).trans p.mode,
      (show v.index 14=A from (c.keep _ (by decide)).trans named.src),
      (show v.index 25=M from (c.keep _ (by decide)).trans ((f.keep _ (by decide)).trans p.mask)),rfl,
      fun i e=>(keep _ (by omega)).trans (h.bits _ e)⟩
  obtain ⟨y,b,d⟩:=Deck.copyRun sc u ready
  refine ⟨y,(q.seq ((pay.seq a).seq b)).mono (by omega),
    named.keep (fun _ _ _=>(d.patch.keep _ (by omega) (by omega)).trans (fix _ (by omega))),
    ⟨fun _ g e=>(d.patch.keep _ (by omega) e).trans (keep _ g),
      d.patch.mem.trans (c.field.trans f.field),d.patch.result.trans (c.res.trans f.res),
      ?_,?_,d.data,d.dst⟩⟩
  · rw [Deck.value,d.patch.value]
    change Deck.value v S=_
    exact c.fee.trans (by rw [Deck.value,f.val];exact h.fee)
  intro i e
  exact (congrFun d.patch.value i).trans ((c.val i e).trans (congrFun f.val i))

#print axioms unpackRun

end Files
end Yard
end Trim
end PortGauge
