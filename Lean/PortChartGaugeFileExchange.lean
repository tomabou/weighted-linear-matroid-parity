import PortChartGaugeFileCap

/-! One reversible exchange of a transient owner paint word and a stable forwarding word. The other three owner fields are never overwritten. -/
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

def offset (T N : Nat) := T+2*N
def auxBase (V N : Nat) := V+15*N
def active (A B d j : Nat) := (∃i,i<d ∧ j=A+4*i) ∨ (B≤j ∧ j<B+d)
def quiet (i : Nat) := i<30 ∨ 31<i ∧ i<35 ∨ 36<i
def trade := block [.get 35 30,.get 36 31,.save 30 36,.save 31 35,.inc 31] ;;ₚ Replay.many 30 4
def sweep := loop (.le 32 30) trade

structure Swapped (x y : Ctrl F P) (A B d : Nat) : Prop where
  first : ∀i,i<d → y.index (A+4*i)=x.index (B+i)
  second : ∀i,i<d → y.index (B+i)=x.index (A+4*i)
  rest : ∀i,quiet i → ¬active A B d i → y.index i=x.index i
  walk : y.index 30=A+4*d
  side : y.index 31=B+d
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Swapped.cons (p : Swapped x y A B 1) (q : Swapped y z (A+4) (B+1) d)
    (lo : 49≤A) (hi : A+4*(d+1)≤B) : Swapped x z A B (d+1) := by
  refine ⟨?_,?_,?_,by rw [q.walk];omega,by rw [q.side];omega,q.field.trans p.field,
    q.val.trans p.val,q.res.trans p.res⟩
  · intro i s
    cases i with
    | zero =>
      rw [q.rest _ (by unfold quiet;omega) (by unfold active;omega)]
      exact p.first 0 (by decide)
    | succ i =>
      rw [show A+4*(i+1)=A+4+4*i by omega,q.first _ (by omega),
        p.rest _ (by unfold quiet;omega) (by unfold active;omega)]
      congr 1;omega
  · intro i s
    cases i with
    | zero =>
      rw [q.rest _ (by unfold quiet;omega) (by unfold active;omega)]
      exact p.second 0 (by decide)
    | succ i =>
      rw [show B+(i+1)=B+1+i by omega,q.second _ (by omega),
        p.rest _ (by unfold quiet;omega) (by unfold active;omega)]
      congr 1;omega
  intro i s n
  apply Eq.trans (q.rest _ s ?_) (p.rest _ s ?_)
  · rintro (⟨j,h,r⟩|h)
    · exact n (Or.inl ⟨j+1,by omega,by omega⟩)
    exact n (Or.inr (by omega))
  rintro (⟨j,h,r⟩|h)
  · exact n (Or.inl ⟨j,by omega,r⟩)
  exact n (Or.inr (by omega))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem tradeRun (sc : Scalars P) (u : Input F P)
    (ptr : x.index 30=A) (addr : x.index 31=B)
    (lo : 49≤A) (hi : A+4≤B) :
    ∃y,Runs sc u trade x y 9 ∧ Swapped x y A B 1 := by
  let v := setI (setI (setI (setI (setI x 35 (x.index A)) 36 (x.index B))
    A (x.index B)) B (x.index A)) 31 (B+1)
  have s : Runs sc u (block [.get 35 30,.get 36 31,.save 30 36,.save 31 35,.inc 31]) x v 5 := by
    have e : after sc x [.get 35 30,.get 36 31,.save 30 36,.save 31 35,.inc 31]=v := by
      simp [after,act,v,setI,put,ptr,addr,show B≠35 by omega,show 35≠A by omega,
        show 31≠A by omega,show 31≠B by omega]
    rw [←e];exact straight sc u x _
  have next : v.index 30=A := by
    unfold v
    repeat rw [set_ne _ _ (by omega)]
    exact ptr
  refine ⟨_,s.seq (Replay.manyRun sc u v 30 4),?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · intro i e
    have : i=0:=by omega
    subst i
    simp only [v,Nat.add_zero,Nat.mul_zero]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  · intro i e
    have : i=0:=by omega
    subst i
    simp only [v,Nat.add_zero,Nat.mul_zero]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  · intro i h e
    have n₁ : i≠A:=fun z=>e (Or.inl ⟨0,by decide,by omega⟩)
    have n₂ : i≠B:=fun z=>e (Or.inr (by omega))
    unfold quiet at h
    unfold v
    repeat rw [set_ne _ _ (by omega)]
  · rw [set_eq,next]
  rw [set_ne _ _ (by decide)];exact set_eq _ _ _

theorem sweepRun (sc : Scalars P) (u : Input F P)
    (ptr : x.index 30=A) (addr : x.index 31=B) (stop : x.index 32=A+4*d)
    (lo : 49≤A) (hi : A+4*d≤B) :
    ∃y,Runs sc u sweep x y (11*d+1) ∧ Swapped x y A B d := by
  induction d generalizing x A B with
  | zero=>
    have g : test x (.le 32 30) := by rw [test,ptr,stop];omega
    exact ⟨x,(Runs.stop sc u g trade).mono (by decide),
      ⟨by simp,by simp,fun _ _ _=>rfl,ptr,addr,rfl,rfl,rfl⟩⟩
  | succ d ih=>
    have g : ¬test x (.le 32 30):=by rw [test,ptr,stop];omega
    obtain ⟨v,p,a⟩:=tradeRun sc u ptr addr lo (by omega)
    have q : v.index 32=A+4+4*d:=by
      rw [a.rest _ (by unfold quiet;decide) (by unfold active;omega),stop];omega
    obtain ⟨z,r,b⟩:=ih a.walk a.side q (by omega) (by omega)
    exact ⟨z,(Runs.again g p r).mono (by omega),a.cons b lo hi⟩

#print axioms sweepRun

end Repair

end Files
end Yard
end Trim
end PortGauge
