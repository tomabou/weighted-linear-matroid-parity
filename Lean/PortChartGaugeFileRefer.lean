import PortChartGaugeFileChase

/-! Temporary owner routing with exact restoration. The only high-memory words changed are the +1 fields of the active descriptor stream; arbitrary pre-existing owner paints are preserved bit for bit. -/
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

variable {past : Nat→Nat}
open PortSignedCap (exclude)

namespace Repair
variable {a' b' t' m' h' n' : Nat} {ptr orig aux : Nat→Nat} {α : Ctrl F P}

structure Route (x : Ctrl F P) (A D N i o : Nat) : Prop where
  refLow : A+4*N ≤ x.index (D+4*i)+5
  refHigh : x.index (D+4*i)+5<D
  slotLow : 49≤x.index (x.index (D+4*i)+5)
  slotHigh : x.index (x.index (D+4*i)+5)<A
  owner : x.index (x.index (x.index (D+4*i)+5))=A+4*o
  bound : o<N

structure Routed (x y : Ctrl F P) (D d : Nat) : Prop where
  keep : ∀i,stable i → ¬flags D d i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Turned.route (p : Turned x y A B D N d)
    (_lo : 49≤A) (low : A+4*N≤D) (high : D+4*d≤B)
    (e : i<d) (t : Route x A D N i j) :
    clear y D (D+4*d) (D+4*i) ∧ trace y (D+4*i)=x.index (B+j) := by
  obtain ⟨r,s,g,h,l,u⟩:=t
  have a:=p.rest (D+4*i) (by unfold stable;omega) (by unfold active;omega)
  have b:=p.rest (x.index (D+4*i)+5) (by unfold stable;omega) (by unfold active;omega)
  have c:=p.rest (x.index (x.index (D+4*i)+5)) (by unfold stable;omega) (by unfold active;omega)
  constructor
  · unfold clear
    dsimp only
    rw [a,b,c,l];omega
  unfold trace
  rw [a,b,c,l,p.first _ u]

theorem restored (p : Turned x y A B D N d) (r : Followed y z D d)
    (q : Turned z α A B D N d) (lo : 49≤A) (low : A+4*N≤D) (high : D+4*d≤B) :
    Routed x α D d := by
  refine ⟨?_,q.field.trans (r.field.trans p.field),q.val.trans (r.val.trans p.val),
    q.res.trans (r.res.trans p.res)⟩
  intro i s n
  by_cases h : active A B N i
  · rcases h with ⟨j,g,rfl⟩|⟨a,b⟩
    · rw [q.first _ g,r.rest _ (by unfold fresh;omega) (by unfold flags;omega),p.second _ g]
    have u : i-B<N:=by omega
    have e:=q.second _ u
    rw [r.rest _ (by unfold fresh;omega) (by unfold flags;omega),p.first _ u,
      show B+(i-B)=i by omega] at e
    exact e
  rw [q.rest _ s h,r.rest _ (by unfold stable at s;unfold fresh;omega) n,p.rest _ s h]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem updateRun (sc : Scalars P) (u : Input F P) (regs : InputRegs x A B D N d)
    (lo : 49≤A) (low : A+4*N≤D) (high : D+4*d≤B)
    (valid : ∀i,i<d → ∃j, Route x A D N i j) :
    ∃y,Runs sc u update x y (22*N+16*d+13) ∧ Routed x y D d ∧
      ∀ i j,i<d → Route x A D N i j → y.index (D+4*i+1)=x.index (B+j) := by
  obtain ⟨v,p,e⟩:=flipRun sc u regs lo (by omega)
  have g (i : Nat) (h : i<d) : clear v D (D+4*d) (D+4*i) := by
    obtain ⟨j,r⟩:=valid i h
    exact (e.route lo low high h r).1
  obtain ⟨m,r,a⟩:=eachRun sc u e.start e.stop (by omega) g
  have stableRegs : InputRegs m A B D N d := by
    apply regs.move
    intro i x y
    rw [a.rest _ (by unfold fresh;omega) (by unfold flags;omega),
      e.rest _ (by unfold stable;omega) (by unfold active;omega)]
  obtain ⟨y,q,b⟩:=flipRun sc u stableRegs lo (by omega)
  refine ⟨y,((p.seq r).seq q).mono (by omega),restored e a b lo low high,?_⟩
  intro i j h t
  rw [b.rest _ (by unfold stable;omega) (by unfold active;omega),a.exact _ h,
    (e.route lo low high h t).2]

#print axioms updateRun

end Repair

end Files
end Yard
end Trim
end PortGauge
