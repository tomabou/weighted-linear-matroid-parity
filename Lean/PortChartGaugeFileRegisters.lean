import PortChartGaugeFileLifetime

/-! Set up all cap pointers by bounded unary arithmetic from persistent memory, without any extra jump or stronger machine instruction. -/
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

def rangeCmd := (((((runUp 37 36 1 258 ;;ₚ runUp 38 30 1 15) ;;ₚ runUp 39 30 1 8) ;;ₚ runUp 41 36 1 262) ;;ₚ runUp 42 36 1 296) ;;ₚ runUp 43 36 1 297)
def readCmd (t : Table) := (PortRole.recover t ;;ₚ runUp 31 36 1 298) ;;ₚ
  block [.get 30 31,.inc 31,.get 40 31]
def bankCmd (t : Table) := readCmd t ;;ₚ rangeCmd
def jumpFee (N : Nat) := 1154*N+18
def readFee (N : Nat) := PortScanMeta.fee N+1+(N*301+3)+3
def bankFee (N : Nat) := readFee N+jumpFee N

structure Root (x : Ctrl F P) (R N V d : Nat) : Prop where
  dim : x.index 1=N
  mine : x.index 30=V
  base : x.index 36=R
  stop : x.index 40=V+8*N+4*d

structure All (x : Ctrl F P) (n R V d : Nat) : Prop
    extends Inputs x n R V d where
  out : x.index 42=Files.out R (physical n)
  null : x.index 43=zeroCell R (physical n)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem rangeRun (sc : Scalars P) (u : Input F P) (r : Root x R (physical n) V d) :
    ∃y,Runs sc u rangeCmd x y (jumpFee (physical n)) ∧ Untouched x y 10 48 ∧ All y n R V d := by
  obtain ⟨y0,p0,e0⟩:=runUpRun sc u x 37 36 1 258 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y1,p1,e1⟩:=runUpRun sc u y0 38 30 1 15 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y2,p2,e2⟩:=runUpRun sc u y1 39 30 1 8 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y3,p3,e3⟩:=runUpRun sc u y2 41 36 1 262 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y4,p4,e4⟩:=runUpRun sc u y3 42 36 1 296 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y5,p5,e5⟩:=runUpRun sc u y4 43 36 1 297 (by decide) (by unfold guard;omega) (by decide) (by decide)
  rw [e0.keep 1 (by unfold guard;omega)] at p1 e1
  rw [e1.keep 1 (by unfold guard;omega)] at p2 e2
  rw [e0.keep 1 (by unfold guard;omega)] at p2 e2
  rw [e2.keep 1 (by unfold guard;omega)] at p3 e3
  rw [e1.keep 1 (by unfold guard;omega)] at p3 e3
  rw [e0.keep 1 (by unfold guard;omega)] at p3 e3
  rw [e3.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e2.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e1.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e0.keep 1 (by unfold guard;omega)] at p4 e4
  rw [e4.keep 1 (by unfold guard;omega)] at p5 e5
  rw [e3.keep 1 (by unfold guard;omega)] at p5 e5
  rw [e2.keep 1 (by unfold guard;omega)] at p5 e5
  rw [e1.keep 1 (by unfold guard;omega)] at p5 e5
  rw [e0.keep 1 (by unfold guard;omega)] at p5 e5

  have f:=(((((e0.toSame.trans e1.toSame).trans e2.toSame).trans e3.toSame).trans e4.toSame).trans e5.toSame)
  refine ⟨y5,(((((p0.seq p1).seq p2).seq p3).seq p4).seq p5).mono ?_,⟨fun _ i=>f.keep _ (by unfold guard;omega),f.field,f.val,f.res⟩,
    ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
  · unfold jumpFee;rw [r.dim];omega
  · rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.out,r.base,r.dim,Nat.mul_comm (physical n) 258]
    unfold base offset PortScanArena.mark;omega
  · rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.out,e0.kept _ (by decide) (by decide),r.mine,r.dim,Nat.mul_comm (physical n) 15];rfl
  · rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.out,e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r.mine,r.dim,Nat.mul_comm (physical n) 8]
  · rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r.stop]
  · rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.out,e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r.base,r.dim,Nat.mul_comm (physical n) 262]
    unfold base offset PortScanArena.mark;omega
  · rw [e5.kept _ (by decide) (by decide),e4.out,e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r.base,r.dim,Nat.mul_comm (physical n) 296];rfl
  · rw [e5.out,e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r.base,r.dim,Nat.mul_comm (physical n) 297];rfl

theorem readRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n)
    (reg : Registry x (physical u.n) R V d) (pos : 64≤physical u.n) :
    ∃y,Runs sc u (readCmd t) x y (readFee (physical u.n)) ∧
      Untouched x y 10 48 ∧ Root y R (physical u.n) V d := by
  obtain ⟨v,b,g,r,_⟩:=PortRole.recoverRun sc sp
  obtain ⟨z,c,h⟩:=runUpRun sc u v 31 36 1 298 (by decide) (by unfold guard;omega) (by decide) (by decide)
  have e : v.index 1=physical u.n:=(g.same _ (by decide)).trans dim
  have p : v.index 36=R:=r.trans a.first
  rw [e,p,Nat.mul_comm (physical u.n) 298] at h
  rw [e] at c
  let y:=after sc z [.get 30 31,.inc 31,.get 40 31]
  have u₀ : Runs sc u (block [.get 30 31,.inc 31,.get 40 31]) z y 3:=straight sc u z _
  have hold (i : Nat) (hi : i<10 ∨ 48<i) : z.index i=x.index i :=
    (h.kept _ (by omega) (by omega)).trans (g.same _ (by omega))
  have keep (i : Nat) (hi : i<10 ∨ 48<i) : y.index i=x.index i := by
    simp only [y,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact hold _ hi
  have ptr : z.index 31=rootCell R (physical u.n):=h.out
  have floor : 49≤rootCell R (physical u.n):=by unfold rootCell;omega
  refine ⟨y,((b.seq c).seq u₀).mono (by unfold readFee;omega),⟨keep,h.field.trans g.field,
    h.val.trans g.val,h.res.trans g.res⟩,⟨(keep _ (by decide)).trans dim,?_,?_,?_⟩⟩
  · change z.index (z.index 31)=_
    rw [ptr,hold _ (by omega),reg.base]
  · change z.index 36=_
    rw [h.kept _ (by decide) (by decide),p]
  simp only [y,after,act,set_eq,set_ne _ _ (show 31≠30 by decide),ptr]
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega),hold _ (by omega),reg.endAt]

theorem bankRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n)
    (reg : Registry x (physical u.n) R V d) (pos : 64≤physical u.n) :
    ∃y,Runs sc u (bankCmd t) x y (bankFee (physical u.n)) ∧ Untouched x y 10 48 ∧ All y u.n R V d := by
  obtain ⟨v,b,f,p⟩:=readRun sc sp a dim reg pos
  obtain ⟨y,c,g,q⟩:=rangeRun sc u p
  exact ⟨y,b.seq c,⟨fun _ e=>(g.same _ e).trans (f.same _ e),g.field.trans f.field,
    g.val.trans f.val,g.res.trans f.res⟩,q⟩

#print axioms bankRun

end Repair

end Files
end Yard
end Trim
end PortGauge
