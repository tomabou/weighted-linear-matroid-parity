import PortChartGaugeFileStep

/-! Rebuild the reusable signed cut file by traversing the compacting epoch's physically sealed cards; the source key and compact key remain different words. -/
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

def Batch (x : Ctrl F P) (N S F₀ M T U : Nat) (w : Books P)
    (b : Alias) (ks : List Nat) : Prop :=
  ∀ i (e : i<ks.length),
  Saved x N (S+8*i) (M+N*i) T U w (b.put ks[i]) ks[i] ∧
  Pin x (S+8*i) (F₀+4*i) T U w (b.put ks[i])

theorem Frame.join (f : Frame x y S F₀ M N 1)
    (g : Frame y z (S+8) (F₀+4) (M+N) N d) :
    Frame x z S F₀ M N (d+1) := by
  refine ⟨?_,?_,g.field.trans f.field,g.res.trans f.res⟩
  · intro i s a b c
    rw [Nat.mul_succ N] at c
    exact (g.keep _ s (by omega) (by omega) (by omega)).trans
      (f.keep _ s (by omega) (by omega) (by rw [Nat.mul_one];omega))
  intro i a
  exact (g.val _ (by omega)).trans (f.val _ (by omega))

theorem Frame.later (f : Frame x y S F₀ M N 1)
    (v : Stamped x N v₀ a₀ b₀ J D A ks)
    (lo : 49≤S) (l : S+8≤F₀) (r : F₀+4≤M)
    (s : M+N≤J) (p : M+N≤D) (a : M+N≤A) :
    Stamped y N v₀ a₀ b₀ J D A ks := by
  have eq (i : Nat) (e : M+N≤i) := f.keep i (by unfold simple;omega)
    (by omega) (by omega) (by rw [Nat.mul_one];omega)
  refine v.move (fun _ h _=>eq _ (by omega)) (fun _ h _=>eq _ (by omega))
    (fun _ h _=>eq _ (by omega)) ?_
  intro i h _
  simp only [Deck.value,f.val i (by omega),f.val (i+1) (by omega)]

theorem cons (head : Saved x N S M T U v₀ (b₀.put k) k)
    (pin : Pin x S F₀ T U v₀ (b₀.put k))
    (tail : Batch y N (S+8) (F₀+4) (M+N) T U v₀ b₀ ks)
    (f : Frame x y (S+8) (F₀+4) (M+N) N ks.length)
    (l : (v₀.link (b₀.put k)).1<N)
    (lo : 49≤T) (small : T+2*N≤S)
    (s : S+8*(ks.length+1)≤F₀) (p : F₀+4*(ks.length+1)≤M) :
    Batch y N S F₀ M T U v₀ b₀ (k::ks) := by
  intro i e
  cases i with
  | zero=>
    simp only [List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero]
    refine ⟨head.move ?_ ?_ ?_,pin.move ?_ ?_⟩
    · intro i a b; exact f.keep _ (by unfold simple;omega) (by omega) (by omega) (by omega)
    · intro i a b; exact f.keep _ (by unfold simple;omega) (by omega) (by omega) (by omega)
    · simp only [Deck.value,f.val S (by omega),f.val (S+1) (by omega)]
    · intro i a b; exact f.keep _ (by unfold simple;omega) (by omega) (by omega) (by omega)
    unfold slot
    exact f.keep _ (by unfold simple;omega) (by omega) (by omega) (by omega)
  | succ i=>
    rw [List.getElem_cons_succ,Nat.mul_succ N,
      show S+8*(i+1)=S+8+8*i by omega,show M+(N*i+N)=M+N+N*i by omega,
      show F₀+4*(i+1)=F₀+4+4*i by omega]
    exact tail i (by simpa using e)

def loopCmd := loop (.le 24 10) one
def loopFee (N d : Nat) := d*(24*N+76)+1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem loopRun (sc : Scalars P) (u : Input F P)
    (p : Control x N J D E S M F₀ T U)
    (v : Stamped x N v₀ a₀ b₀ J D A ks) (mem : ∀k∈ks,k∈v₀.cs)
    (l : ∀k∈ks,((ledger a₀ b₀ v₀).link (b₀.put k)).1<N)
    (r : ∀k∈ks,((ledger a₀ b₀ v₀).link (b₀.put k)).2<N)
    (bot : 49≤T) (high : T+2*N≤S) (last : E=J+7*ks.length)
    (room : S+8*ks.length≤F₀) (top : F₀+4*ks.length≤M)
    (wall : M+N*ks.length≤J) (mid : E≤D) (low : E≤A) :
    ∃y,Runs sc u loopCmd x y (loopFee N ks.length) ∧ Frame x y S F₀ M N ks.length ∧
      Control y N E (D+2*ks.length) E (S+8*ks.length) (M+N*ks.length) (F₀+4*ks.length) T U ∧
      Batch y N S F₀ M T U (ledger a₀ b₀ v₀) b₀ ks := by
  induction ks generalizing x J D A S M F₀ with
  | nil=>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at last ⊢
    subst E
    have stop : test x (.le 24 10) := by rw [test,p.card,p.halt];omega
    exact ⟨x,(Runs.stop sc u stop one).mono (by simp [loopFee]),
      ⟨fun _ _ _ _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩,p,by simp [Batch]⟩
  | cons k ks ih=>
    rw [List.length_cons] at last room top wall ⊢
    rw [Nat.mul_succ N] at wall ⊢
    have step : ¬test x (.le 24 10) := by rw [test,p.card,p.halt];omega
    have h : k∈k::ks := List.mem_cons_self
    obtain ⟨z,d,f,c,a,b⟩:=oneRun sc u p (readSeal v.1 (mem k h)) (l k h) (r k h)
      bot high (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨y,e,g,q,t⟩:=ih c (f.later v.2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)) (fun _ a=>mem _ (List.mem_cons_of_mem _ a))
      (fun _ a=>l _ (List.mem_cons_of_mem _ a)) (fun _ a=>r _ (List.mem_cons_of_mem _ a))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨y,(Runs.again step d e).mono ?_,f.join g,?_,cons a b t g (l k h) bot high room top⟩
    · rw [loopFee,loopFee,Nat.succ_mul ks.length];omega
    rw [show D+2*(ks.length+1)=D+2+2*ks.length by omega,
      show S+8*(ks.length+1)=S+8+8*ks.length by omega,
      show M+(N*ks.length+N)=M+N+N*ks.length by omega,
      show F₀+4*(ks.length+1)=F₀+4+4*ks.length by omega]
    exact q

#print axioms loopRun

end Files
end Yard
end Trim
end PortGauge
