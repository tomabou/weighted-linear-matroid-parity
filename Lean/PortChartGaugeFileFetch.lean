import PortChartGaugeFileLoop

/-! Reload both fixed addresses and both limits from the live frame. The proof does not assume any application knows the root or file addresses at runtime. -/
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

def fetch (t : Table) :=
  (((locate t ;;ₚ Reroll.seek t) ;;ₚ Reroll.takeWord 1 24) ;;ₚ
    Reroll.takeWord 1 34) ;;ₚ Reroll.takeWord 5 33
def fetchFee (n : Nat) := vaultFee n+Reroll.seekFee n+10

structure Fingers (x : Ctrl F P) (N R V J E X : Nat) : Prop where
  dim : x.index 1=N
  vault : x.index 31=V
  base : x.index 36=R
  stop : x.index 24=E
  card : x.index 34=J
  axes : x.index 33=X

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
theorem addressesRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n) :
    ∃y,Runs sc u (locate t) x y (vaultFee u.n) ∧ Untouched x y 10 39 ∧
      y.index 30=vault u.n R+3*(physical u.n*physical u.n) ∧ y.index 31=vault u.n R ∧ y.index 36=R := by
  have pos : 0<u.n:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  obtain ⟨v,r,g,f,k⟩:=PortRole.recoverRun sc sp
  let m:=setI (setI v 37 (v.index 2)) 2 (v.index 36)
  have p : Runs sc u (block [.mov 37 2,.mov 2 36]) v m 2:=straight sc u v _
  have atM (i : Nat) (h : i≠2) (l : i<10 ∨ 39<i) : m.index i=x.index i := by
    unfold m
    rw [set_ne _ _ h,set_ne _ _ (by omega)]
    exact g.same i (by omega)
  obtain ⟨z,b,d⟩:=reachRun sc u (physical u.n) (width u.n) m
    ((atM _ (by decide) (by omega)).trans dim) ((atM _ (by decide) (by omega)).trans inner)
  have high : z.index 2=vault u.n R := by
    rw [d.total]
    unfold m vault
    rw [set_eq,f,a.first,Nat.mul_comm (width u.n) 880,Nat.mul_left_comm (physical u.n) 880,
      Nat.mul_left_comm (physical u.n) 880]
  let q:=setI z 31 (z.index 2)
  have h : Runs sc u (block [.mov 31 2]) z q 1:=straight sc u z _
  obtain ⟨w,c,e⟩:=slideRun sc u (physical u.n) (z.index 5) q
    ((d.fixed 1 (by decide) (by decide)).trans ((atM _ (by decide) (by omega)).trans dim)) rfl
  let y:=setI (setI w 30 (w.index 2)) 2 (w.index 37)
  have done : Runs sc u (block [.mov 30 2,.mov 2 37]) w y 2:=straight sc u w _
  refine ⟨y,((((r.seq p).seq b).seq h).seq c |>.seq done).mono (vaultBound pos),
    ⟨?_,e.field.trans (d.field.trans g.field),e.val.trans (d.val.trans g.val),
      e.res.trans (d.res.trans g.res)⟩,?_,?_,?_⟩
  · intro i hi
    unfold y
    by_cases t : i=2
    · rw [t,set_eq,e.fixed _ (by decide) (by decide)]
      unfold q
      rw [set_ne _ _ (by decide),d.fixed _ (by decide) (by decide)]
      unfold m
      rw [set_ne _ _ (by decide),set_eq,g.same _ (by decide)]
    rw [set_ne _ _ t,set_ne _ _ (by omega),e.fixed _ t (by omega)]
    unfold q
    rw [set_ne _ _ (by omega),d.fixed _ t (by omega)]
    exact atM _ t hi
  · unfold y
    rw [set_ne _ _ (by decide),set_eq,e.total]
    change z.index 2+_=_
    rw [high,←Nat.mul_assoc,Nat.mul_comm (_*_) 3]
  · unfold y
    rw [set_ne _ _ (by decide),set_ne _ _ (by decide),e.fixed _ (by decide) (by decide)]
    exact high
  unfold y
  rw [set_ne _ _ (by decide),set_ne _ _ (by decide),e.fixed _ (by decide) (by decide)]
  unfold q
  rw [set_ne _ _ (by decide),d.fixed _ (by decide) (by decide)]
  unfold m
  rw [set_ne _ _ (by decide),set_ne _ _ (by decide),f,a.first]


theorem fetchRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n)
    (ctrl : Words x (control t u.n) p₀) :
    ∃y,Runs sc u (fetch t) x y (fetchFee u.n) ∧ Untouched x y 10 48 ∧
      Fingers y (physical u.n) R (vault u.n R) p₀.B p₀.E p₀.X := by
  have lo := Reroll.controlFloor t u.n
  obtain ⟨v,b,g,_,vlt,base⟩:=addressesRun sc sp a dim inner
  obtain ⟨m,c,e,ptr,k⟩:=Reroll.seekRun sc t u ((g.same _ (by decide)).trans dim)
  obtain ⟨z,d,zi,z₀,z₁,z₂⟩:=Reroll.takeWordRun sc u 24 1 (by decide) ptr lo
  obtain ⟨s,f,si,s₀,s₁,s₂⟩:=Reroll.takeWordRun sc u 34 1 (by decide) z₀ (by omega)
  obtain ⟨y,h,yi,_,y₁,y₂⟩:=Reroll.takeWordRun sc u 33 5 (by decide) s₀ (by omega)
  have keep (i : Nat) (hi : i<10 ∨ 48<i) : y.index i=x.index i := by
    rw [y₂ _ (by omega) (by omega),s₂ _ (by omega) (by omega),z₂ _ (by omega) (by omega),
      k _ (by omega) (by omega),g.same _ (by omega)]
  refine ⟨y,((((b.seq c).seq d).seq f).seq h).mono (by unfold fetchFee;omega),
    ⟨keep,?_,?_,?_⟩,⟨(keep _ (by decide)).trans dim,?_,?_,?_,?_,?_⟩⟩
  · exact (yi.field.trans (si.field.trans zi.field)).trans (e.field.trans g.field)
  · exact (yi.val.trans (si.val.trans zi.val)).trans (e.val.trans g.val)
  · exact (yi.res.trans (si.res.trans zi.res)).trans (e.res.trans g.res)
  · rw [y₂ _ (by decide) (by decide),s₂ _ (by decide) (by decide),z₂ _ (by decide) (by decide),
      k _ (by decide) (by decide),vlt]
  · rw [y₂ _ (by decide) (by decide),s₂ _ (by decide) (by decide),z₂ _ (by decide) (by decide),
      k _ (by decide) (by decide),base]
  · rw [y₂ _ (by decide) (by decide),s₂ _ (by decide) (by decide),z₁,
      k _ (by omega) (by omega),g.same _ (by omega)]
    exact ctrl.stop
  · rw [y₂ _ (by decide) (by decide),s₁,z₂ _ (by omega) (by omega),
      k _ (by omega) (by omega),g.same _ (by omega)]
    exact ctrl.old
  rw [y₁,s₂ _ (by omega) (by omega),z₂ _ (by omega) (by omega),
    k _ (by omega) (by omega),g.same _ (by omega)]
  exact ctrl.labels

#print axioms fetchRun

end Files
end Yard
end Trim
end PortGauge
