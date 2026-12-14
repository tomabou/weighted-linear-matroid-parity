import PortChartGaugeFileFollow

/-! Linear propagation of descriptor references by a single loaded stream. The loop rewrites only word +1 of each active descriptor; the other three words stay fixed. -/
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

def setup := block [.mov 30 37,.mov 31 38,.mov 32 41,.mov 33 39,.mov 34 40]
def flip := setup ;;ₚ sweep
def update := (flip ;;ₚ each) ;;ₚ flip
def stable (i : Nat) := i<30 ∨ 36<i

structure InputRegs (x : Ctrl F P) (A B D N d : Nat) : Prop where
  a : x.index 37=A
  b : x.index 38=B
  start : x.index 39=D
  stop : x.index 40=D+4*d
  endAt : x.index 41=A+4*N

structure Turned (x y : Ctrl F P) (A B D N d : Nat) : Prop where
  first : ∀i,i<N → y.index (A+4*i)=x.index (B+i)
  second : ∀i,i<N → y.index (B+i)=x.index (A+4*i)
  rest : ∀i,stable i → ¬active A B N i → y.index i=x.index i
  start : y.index 33=D
  stop : y.index 34=D+4*d
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem InputRegs.move (h : InputRegs x A B D N d)
    (f : ∀i,37≤i → i≤41 → y.index i=x.index i) : InputRegs y A B D N d :=
  ⟨(f _ (by decide) (by decide)).trans h.a,(f _ (by decide) (by decide)).trans h.b,
    (f _ (by decide) (by decide)).trans h.start,(f _ (by decide) (by decide)).trans h.stop,
    (f _ (by decide) (by decide)).trans h.endAt⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem eachRun (sc : Scalars P) (u : Input F P) (p : x.index 33=D)
    (q : x.index 34=D+4*d) (lo : 49≤D)
    (valid : ∀i,i<d → clear x D (D+4*d) (D+4*i)) :
    ∃y,Runs sc u each x y (16*d+1) ∧ Followed x y D d := by
  induction d generalizing x D with
  | zero=>
    have f : test x (.le 34 33):=by rw [test,p,q];omega
    exact ⟨x,(Runs.stop sc u f follow).mono (by decide),by simp,fun _ _ _=>rfl,p,rfl,rfl,rfl⟩
  | succ d ih=>
    have f : ¬test x (.le 34 33):=by rw [test,p,q];omega
    obtain ⟨z,s,e⟩:=followRun sc u p lo (valid 0 (by omega))
    have help (i : Nat) (h : i<d) :=
      e.rescan lo (valid (i+1) (by omega)) (by omega) (by omega)
    have t : z.index 34=D+4+4*d:=by
      rw [e.rest _ (by unfold fresh;decide) (by unfold flags;omega),q];omega
    have c (i : Nat) (h : i<d) : clear z (D+4) (D+4+4*d) (D+4+4*i) := by
      rw [show D+4+4*d=D+4*(d+1) by omega,show D+4+4*i=D+4*(i+1) by omega]
      exact (help i h).2
    obtain ⟨y,b,r⟩:=ih e.walk t (by omega) c
    refine ⟨y,(Runs.again f s b).mono (by omega),?_,?_,by rw [r.walk];omega,
      r.field.trans e.field,r.val.trans e.val,r.res.trans e.res⟩
    · intro i j
      cases i with
      | zero=>
        rw [r.rest _ (by unfold fresh;omega) (by unfold flags;omega)]
        exact e.exact 0 (by decide)
      | succ i=>
        have a:=r.exact i (by omega)
        rw [show D+4+4*i=D+4*(i+1) by omega] at a
        exact a.trans (help i (by omega)).1
    intro i l n
    apply Eq.trans (r.rest _ l ?_) (e.rest _ l ?_)
    · rintro ⟨j,h,z⟩
      exact n ⟨j+1,by omega,by omega⟩
    rintro ⟨j,h,z⟩
    exact n ⟨j,by omega,z⟩

theorem flipRun (sc : Scalars P) (u : Input F P) (regs : InputRegs x A B D N d)
    (lo : 49≤A) (hi : A+4*N≤B) :
    ∃y,Runs sc u flip x y (11*N+6) ∧ Turned x y A B D N d := by
  let v:=after sc x [.mov 30 37,.mov 31 38,.mov 32 41,.mov 33 39,.mov 34 40]
  have p : Runs sc u setup x v 5:=straight sc u x _
  have k (i : Nat) (h : stable i) : v.index i=x.index i := by
    unfold stable at h
    simp only [v,after,act]
    repeat rw [set_ne _ _ (by omega)]
  obtain ⟨y,a,e⟩:=sweepRun sc u (x:=v) regs.a regs.b regs.endAt lo hi
  refine ⟨y,(p.seq a).mono (by omega),?_,?_,?_,?_,?_,e.field,e.val,e.res⟩
  · intro i t;exact (e.first i t).trans (k _ (by unfold stable;omega))
  · intro i t;exact (e.second i t).trans (k _ (by unfold stable;omega))
  · intro i h t;exact (e.rest _ (by unfold stable at h;unfold quiet;omega) t).trans (k _ h)
  · rw [e.rest _ (by unfold quiet;decide) (by unfold active;omega)]
    exact regs.start
  rw [e.rest _ (by unfold quiet;decide) (by unfold active;omega)]
  exact regs.stop

#print axioms eachRun
#print axioms flipRun

end Repair

end Files
end Yard
end Trim
end PortGauge
