import WordClockSortRun
import WordPriceOrigin
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Clock

open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}


open WordClockMin (task role pair bid first cutoff)
open WordRAM.Native.Stitch WordPairMachine
variable {test:Nat→Bool} {up:Bool} {r₁ r₂ r₃ : Nat}

open FiveIndexCost (depth)
open WordClockMin (misses)
def cost (r w:Nat) := 128+387*r+77*w
def bundle (r w:Nat) := 7*cost r w
def tax (u:Input F P) (r w:Nat) := 128*depth (6*grand u)*cost r w
def baseFee (u:Input F P) (r w:Nat) := 128*grand u*tax u r w

/-- Per actual clock. Four bank sort budgets at full axis width, two
boundaries on each of two lanes per axis, all cap contenders, and all
comparisons of the exact published tournament. The additional reserve of
four times seven atomic scans per path witness covers bookkeeping at this scale;
physical execution of that bookkeeping is a separate obligation. -/
def core (x:Sheet F P) (r w:Nat) :=
  let t:=task x
  let d:=FiveScanFast.height t
  let n:=t.xs.length
  4*Agenda.sortCharge r w d n +
  4*n*(5+d*(274+2427*r+209*w)) +
  (x.book.cs.length+(WordClockTrace.contests t).length)*(268+2427*r+209*w) +
  (4*FiveIndexCost.allowance t + 32*n)*bundle r w

theorem bankCost {n d G:Nat} (sz:n≤6*G) (pos:0<G)
    (hd:d=n.log2+1) (r w:Nat) :
    4*Agenda.sortCharge r w d n + 4*n*(5+d*(274+2427*r+209*w))
      ≤ 128*G*depth (6*G)*bundle r w := by
  have le:d≤depth (6*G):=by
    have:=FiveIndexCost.monotone (show n≤2*(6*G) by omega)
    unfold depth;omega
  have pow:2^d≤12*G:=by
    rw [hd,Nat.pow_succ]
    by_cases h:n=0
    · simp [h];omega
    have:=Nat.log2_self_le h;omega
  let D:=depth (6*G)
  have dp:1≤D:=by unfold D depth;omega
  have less:n*d≤6*G*D:=Nat.mul_le_mul sz le
  have unit:128≤bundle r w:=by unfold bundle cost;omega
  have a:=Nat.mul_le_mul_right (bundle r w) less
  have b:=Nat.mul_le_mul_left (G*D) unit
  have c:=Nat.le_mul_of_pos_right G dp
  unfold Agenda.sortCharge
  have xx:=Nat.mul_le_mul_left (n*d) (show 7+Clock.unit r w≤bundle r w by unfold Clock.unit bundle cost;omega)
  have yy:=Nat.mul_le_mul_left (n*d) (show 274+2427*r+209*w≤bundle r w by unfold bundle cost;omega)
  rw [Nat.mul_add (4*n),←Nat.mul_assoc (4*n) d]
  unfold D at *
  rw [Nat.mul_comm _ 128] at b
  simp only [Nat.mul_assoc, Nat.mul_comm n 5] at a b xx yy ⊢
  omega

theorem core_le (sz:(task x).xs.length≤6*grand u) (pos:0<grand u)
    (keys:x.book.cs.length≤2*grand u) (r w:Nat) :
    core x r w ≤ baseFee u r w + (FiveScan.run (task x)).misses.length*tax u r w := by
  let n:=(task x).xs.length
  let D:=depth (6*grand u)
  let z:=(FiveScan.run (task x)).misses.length
  have wz : (FiveScan.run (task x)).winner.toList.length≤1:=by
    cases (FiveScan.run (task x)).winner <;>simp
  have a:=bankCost sz pos rfl r w
  obtain ⟨small,high⟩:=FiveIndexCost.one (task x) sz
  have cnt:=(WordClockTrace.actual (task x)).2
  have dp:1≤D:=by unfold D depth;omega
  have g:=Nat.le_mul_of_pos_right (grand u) dp
  have rank: x.book.cs.length + (WordClockTrace.contests (task x)).length +
      (4*FiveIndexCost.allowance (task x)+32*n) ≤ 1024*grand u*D + 16*z*D := by
    have p: (6*(6*grand u)+2*FiveScan.reads (task x)) * D ≤
        (38*grand u+2*z)*D := by
      apply Nat.mul_le_mul_right;unfold FiveScan.reads z;omega
    have h:=Nat.le_trans high p
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at h
    rw [Nat.mul_assoc 1024,Nat.mul_assoc 16]
    unfold n;omega
  have h:=Nat.mul_le_mul_right (bundle r w) rank
  rw [Nat.add_mul,Nat.add_mul (1024*grand u*D)] at h
  have s:=Nat.mul_le_mul_left (x.book.cs.length + (WordClockTrace.contests (task x)).length)
    (show 268+2427*r+209*w≤bundle r w by unfold bundle cost;omega)
  unfold core baseFee tax
  dsimp only
  unfold bundle at a h s ⊢
  unfold D z n at *
  simp only [FiveScanFast.height,Nat.mul_assoc,Nat.mul_left_comm _ 7,Nat.mul_left_comm (grand u) 128,
    Nat.mul_left_comm (List.length _) 128] at a h s ⊢
  omega

variable {p : Ready sc u x} {bill:Bill}
theorem paidCore (tr:Debit p D y E bill) (track:Tracked u x D) (legal:u.Legal)
    (on:bill.ticks=1) (r w:Nat) :
    core x.pre r w ≤ baseFee u r w + (misses x bill).length*tax u r w := by
  have n : (task x.pre).xs.length≤6*grand u:= by
    rw [(WordClockMin.law tr).size on];exact (WordClockMin.length p track).1
  rw [misses,ite_eq_left on]
  have c:=WordSize.tickets p track
  exact core_le n (WordAudit.sizes legal).1 c _ _

#print axioms paidCore
end Clock
end WordAudit


