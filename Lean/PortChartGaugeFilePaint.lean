import PortChartGaugeFileActive

/-! Initialize the forwarding mirror from actual tagged owner words. Each marker is decoded once in the charged quadratic initialization, never on the ordinary linear re-arm path. -/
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

open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
def decode (U i : Nat) := if i=0 then 0 else U+i-1

theorem code (U : Nat) (a : Option Nat) : decode U (encode a)=role U a := by
  cases a <;> simp [encode,decode,role]

def pick := block [.get 35 30] ;;ₚ fork (.le 35 33) (block [.lit 36 0])
  (runUp 36 40 35 1 ;;ₚ block [.dec 36])
def paint := pick ;;ₚ block [.save 31 36,.save 32 31,.inc 30,.inc 31,.inc 32]
def build := loop (.le 34 30) paint

def cold (i : Nat) := i≠11 ∧ (i<30 ∨ 32<i ∧ i<35 ∨ 36<i)
structure Painted (x y : Ctrl F P) (T L D U m : Nat) : Prop where
  data : ∀i,i<m → y.index (L+i)=decode U (x.index (T+i))
  addr : ∀i,i<m → y.index (D+i)=L+i
  keep : ∀i,cold i → i<L ∨ L+m≤i → i<D ∨ D+m≤i → y.index i=x.index i
  tag : y.index 30=T+m
  left : y.index 31=L+m
  right : y.index 32=D+m
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Painted.join (a : Painted x y T L D U 1)
    (b : Painted y z (T+1) (L+1) (D+1) U d) (lo : 49≤T) (h : T+d+1≤L)
    (high : L+d+1≤D) : Painted x z T L D U (d+1) := by
  refine ⟨?_,?_,?_,by rw [b.tag];omega,by rw [b.left];omega,by rw [b.right];omega,
    b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩
  · intro i e
    cases i with
    | zero =>
      rw [b.keep _ (by unfold cold;omega) (by omega) (by omega)]
      exact a.data 0 (by decide)
    | succ i =>
      rw [show L+(i+1)=L+1+i by omega,b.data _ (by omega),
        a.keep _ (by unfold cold;omega) (by omega) (by omega),show T+1+i=T+(i+1) by omega]
  · intro i e
    cases i with
    | zero =>
      rw [b.keep _ (by unfold cold;omega) (by omega) (by omega)]
      exact a.addr 0 (by decide)
    | succ i =>
      rw [show D+(i+1)=D+1+i by omega,b.addr _ (by omega)];omega
  intro i e g p
  rw [b.keep _ e (by omega) (by omega),a.keep _ e (by omega) (by omega)]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem pickRun (sc : Scalars P) (u : Input F P)
    (tag : x.index 30=T) (zero : x.index 33=0) (role : x.index 40=U)
    (sm : x.index T≤N) :
    ∃y,Runs sc u pick x y (4*N+7) ∧ y.index 36=decode U (x.index T) ∧
      (∀i,i≠11 → i≠35 → i≠36 → y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  let v:=setI x 35 (x.index (x.index 30))
  have p : Runs sc u (block [.get 35 30]) x v 1:=straight sc u x _
  have src : v.index 35=x.index T:=by unfold v;rw [set_eq,tag]
  have z : v.index 33=0:=zero
  by_cases c : x.index T=0
  · have t : test v (.le 35 33):=by rw [test,src,z,c];omega
    have e : Runs sc u (block [.lit 36 0]) v (setI v 36 0) 1:=straight sc u v _
    refine ⟨_,(p.seq (Runs.yes t e _)).mono (by omega),by rw [set_eq,c];rfl,?_,rfl,rfl,rfl⟩
    intro i _ j k
    unfold v;rw [set_ne _ _ k,set_ne _ _ j]
  have t : ¬test v (.le 35 33):=by rw [test,src,z];omega
  obtain ⟨m,r,f⟩:=runUpRun sc u v 36 40 35 1 (by decide) (by unfold guard;omega) (by decide) (by decide)
  have base : v.index 40=U:=role
  let y:=setI m 36 (m.index 36-1)
  have e : Runs sc u (block [.dec 36]) m y 1:=straight sc u m _
  refine ⟨y,(p.seq (Runs.no t (r.seq e) _)).mono (by omega),?_,?_,f.field,f.val,f.res⟩
  · unfold y;rw [set_eq,f.out,src,base,Nat.mul_one,decode,ite_eq_right c]
  intro i k l s
  unfold y
  rw [set_ne _ _ s,f.kept _ k s]
  exact set_ne _ _ l

#print axioms pickRun

end Repair

end Files
end Yard
end Trim
end PortGauge
