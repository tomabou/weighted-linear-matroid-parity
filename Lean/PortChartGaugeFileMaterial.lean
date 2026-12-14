import PortChartGaugeFileStart

/-! Materialization from actual compacted records. No slot, card or pointer in the destination interval is assumed to have a pre-existing useful value. -/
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

def cmd (t : Table) := startCmd t ;;ₚ loopCmd
def fee (n : Nat) := startFee n+loopFee (physical n) (physical n)
def stable (V N i : Nat) :=
  (i<10 ∨ 49≤i) ∧ (i<V ∨ V+12*N≤i) ∧ (i<V+16*N ∨ tail V N≤i)

structure Held (x y : Ctrl F P) (V N : Nat) : Prop where
  keep : ∀i,stable V N i → y.index i=x.index i
  val : ∀i,i<V ∨ V+8*N≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

structure Built (x : Ctrl F P) (N V T U : Nat) (w : Books P)
    (b : Alias) (ks : List Nat) : Prop where
  data : Batch x N V (V+8*N) (V+16*N) T U w b ks
  dim : x.index 1=N
  deck : x.index 26=V+8*N+4*ks.length
  endS : x.index 23=V+8*ks.length
  endM : x.index 25=V+16*N+N*ks.length

theorem Frame.held (h : Frame y z V (V+8*N) (V+16*N) N d)
    (f : Untouched x y 10 48) (len : d≤N) (wall : V+16*N+N*d≤tail V N) :
    Held x z V N := by
  refine ⟨?_,?_,h.field.trans f.field,h.res.trans f.res⟩
  · rintro i ⟨p,q,r⟩
    exact (h.keep _ (by unfold simple;omega) (by omega) (by omega) (by omega)).trans
      (f.same _ (by omega))
  intro i m
  rw [h.val _ (by omega),f.val]

theorem loopMono (h : d≤N) : loopFee N d≤loopFee N N :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem StampedHigh (h : Stamped x N v₀ a₀ b₀ B (X+N) A ks)
    (e : Untouched x y 10 48) (l : 49≤B) (p : B≤X) (q : B≤A) :
    Stamped y N v₀ a₀ b₀ B (X+N) A ks := by
  refine h.move (fun _ h _=>e.same _ (by omega)) (fun _ h _=>e.same _ (by omega))
    (fun _ h _=>e.same _ (by omega)) ?_
  intro i _ _
  simp only [Deck.value,e.val]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem material (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n)
    (ctrl : Words x (control t u.n) p₀)
    (f : Fenced t u R b p₀)
    (st : Stamped x (physical u.n) v₀ a₀ b₀ p₀.B (p₀.X+physical u.n) p₀.R v₀.cs.reverse)
    (num : v₀.cs.reverse.length=(b.old++b.new).length) (short : v₀.cs.reverse.length≤physical u.n)
    (bound : ∀k∈v₀.cs,((ledger a₀ b₀ v₀).link (b₀.put k)).1<physical u.n ∧
      ((ledger a₀ b₀ v₀).link (b₀.put k)).2<physical u.n) :
    ∃y,Runs sc u (cmd t) x y (fee u.n) ∧ Held x y (vault u.n R) (physical u.n) ∧
      Built y (physical u.n) (vault u.n R) (PortScanArena.mark u.n R) (PortRole.bank u.n R)
        (ledger a₀ b₀ v₀) b₀ v₀.cs.reverse := by
  have hn:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have zone:=space hn short R
  have cap:=zone.stripe
  unfold masks at cap
  have nonzero:=zone.nonzero
  have lower:=zone.upper
  have last:=f.place.endAt
  have gap:=f.spare
  have order:=f.place.order
  have ref : 49≤R:=Nat.le_trans (Reroll.controlFloor _ _) (Nat.le_trans (Nat.le_add_right _ 17) f.low)
  obtain ⟨z,p,q,g⟩:=startRun sc sp a dim inner ctrl
  have link (k : Nat) (h : k∈v₀.cs.reverse):=List.mem_reverse.mp h
  obtain ⟨y,e,frame,c,batch⟩:=loopRun sc u g (StampedHigh st q (by omega) (by omega) (by omega))
    link (fun k m=>(bound _ (link _ m)).1) (fun k m=>(bound _ (link _ m)).2)
    (by unfold PortScanArena.mark;omega) (by unfold PortScanArena.mark;omega)
    (by rw [last,num]) (by omega) (by omega) (by unfold tail at cap;omega) (by omega) (by omega)
  exact ⟨y,(p.seq e).mono (Nat.add_le_add_left (loopMono short) _),frame.held q short cap,
    ⟨batch,c.dim,c.deck,c.dest,c.mask⟩⟩

#print axioms material

end Files
end Yard
end Trim
end PortGauge
