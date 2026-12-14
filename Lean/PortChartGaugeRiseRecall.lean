import PortChartGaugeRiseTranslate

/-! Reopen the persistent root after an append; the expensive vault locator is not called. The existing header gives both the stable base and previous descriptor count. -/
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

open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open ForestLine.Executable (Desk)
open PortSeat (Locator freshMask table)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
namespace Rise
variable {m r' b k₁ v₁' prim raw p₁ t₀ : Nat} {x₀ : Ctrl F P}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem warmStrong (sc : Scalars P) (u : Input F P) (dim : x.index 1=N)
    (r : x.index 36=R) (v : x.index 31=V) (back : x.index 44=V)
    (endAt : x.index 46=V+8*N+4*d) :
    ∃y,Runs sc u warm x y (warmFee N) ∧ Untouched x y 10 48 ∧ Begin y R V N d ∧ y.index 36=R := by
  obtain ⟨y0,p0,e0⟩:=runUpRun sc u x 30 36 1 264 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y1,p1,e1⟩:=runUpRun sc u y0 32 31 1 15 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y2,p2,e2⟩:=runUpRun sc u y1 34 36 1 265 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y3,p3,e3⟩:=runUpRun sc u y2 40 36 1 280 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y4,p4,e4⟩:=runUpRun sc u y3 45 36 1 298 (by decide) (by unfold guard;omega) (by decide) (by decide)
  obtain ⟨y5,p5,e5⟩:=runUpRun sc u y4 31 31 1 14 (by decide) (by unfold guard;omega) (by decide) (by decide)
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

  let y:=setI y5 33 0
  have p : Runs sc u (block [.lit 33 0]) y5 y 1:=straight sc u y5 _
  have h:=(((((e0.toSame.trans e1.toSame).trans e2.toSame).trans e3.toSame).trans e4.toSame).trans e5.toSame)
  refine ⟨y,((((((p0.seq p1).seq p2).seq p3).seq p4).seq p5).seq p).mono (by unfold warmFee;rw [dim];omega),
    ⟨?_,h.field,h.val,h.res⟩,⟨?_,?_,?_,rfl,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i l
    unfold y
    rw [set_ne _ _ (by omega),h.keep _ (by unfold guard;omega)]
  · change y5.index 30=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.out,r,dim,Nat.mul_comm N 264]
  · change y5.index 31=_
    rw [e5.out,e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),v,dim,Nat.mul_comm N 14];rfl
  · change y5.index 32=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.out,e0.kept _ (by decide) (by decide),v,dim,Nat.mul_comm N 15];rfl
  · change y5.index 34=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.out,e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r,dim,Nat.mul_comm N 265];omega
  · change y5.index 40=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.out,e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r,dim,Nat.mul_comm N 280]
  · change y5.index 45=_
    rw [e5.kept _ (by decide) (by decide),e4.out,e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r,dim,Nat.mul_comm N 298];rfl
  · change y5.index 44=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),back]
  · change y5.index 46=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),endAt]


  · change y5.index 36=_
    rw [e5.kept _ (by decide) (by decide),e4.kept _ (by decide) (by decide),e3.kept _ (by decide) (by decide),e2.kept _ (by decide) (by decide),e1.kept _ (by decide) (by decide),e0.kept _ (by decide) (by decide),r]

def recall (t : Table) (inc : Nat) :=
  ((readCmd t ;;ₚ block [.mov 31 30,.mov 44 30,.mov 46 40]) ;;ₚ Replay.many 46 (4*inc)) ;;ₚ warm
def recallFee (N inc : Nat) := readFee N+3+4*inc+warmFee N

theorem recallRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n)
    (reg : Registry x (physical u.n) R V d) (pos : 64≤physical u.n) (inc : Nat) :
    ∃y,Runs sc u (recall t inc) x y (recallFee (physical u.n) inc) ∧
      Untouched x y 10 48 ∧ Begin y R V (physical u.n) (d+inc) ∧ y.index 36=R := by
  obtain ⟨v,b,e,r⟩:=readRun sc sp a dim reg pos
  let m:=after sc v [.mov 31 30,.mov 44 30,.mov 46 40]
  let z:=setI m 46 (m.index 46+4*inc)
  have p : Runs sc u (block [.mov 31 30,.mov 44 30,.mov 46 40]) v m 3:=straight sc u v _
  have h : z.index 46=V+8*physical u.n+4*(d+inc):=by
    change v.index 40+4*inc=_
    rw [r.stop];omega
  obtain ⟨y,c,g,w,l⟩:=warmStrong sc u (x:=z) r.dim r.base r.mine r.mine h
  refine ⟨y,((b.seq p).seq (Replay.manyRun sc u m 46 (4*inc))).seq c,
    ⟨?_,g.field.trans e.field,g.val.trans e.val,g.res.trans e.res⟩,w,l⟩
  intro i n
  rw [g.same _ n]
  simp only [z,m,after,act]
  repeat rw [set_ne _ _ (by omega)]
  exact e.same _ n


def marker := ((runUp 38 36 1 55 ;;ₚ block [.get 18 38,.inc 18]) ;;ₚ runUp 39 40 18 1) ;;ₚ
  block [.inc 18]
def markerFee (N : Nat) := 62*N+9

theorem markerRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=physical u.n)
    (base : x.index 36=R) (hot : Begin x R V (physical u.n) d)
    (stored : x.index (R+55*physical u.n)=2*k) (pair : 2*k+1<physical u.n) :
    ∃y,Runs sc u marker x y (markerFee (physical u.n)) ∧ Untouched x y 10 48 ∧
      Begin y R V (physical u.n) d ∧ y.index 18=2*k+1+1 ∧
      y.index 39=R+280*physical u.n+(2*k+1) := by
  obtain ⟨v,b,f⟩:=runUpRun sc u x 38 36 1 55 (by decide) (by unfold guard;decide)
    (by decide) (by decide)
  rw [dim] at b f
  rw [base,Nat.mul_comm (physical u.n) 55] at f
  have pos : 64≤physical u.n:=by unfold physical at *;omega
  let m:=after sc v [.get 18 38,.inc 18]
  have p : Runs sc u (block [.get 18 38,.inc 18]) v m 2:=straight sc u v _
  have tip : m.index 18=2*k+1:=by
    change v.index (v.index 38)+1=_
    rw [f.out,f.kept _ (by omega) (by omega),stored]
  have role : m.index 40=R+280*physical u.n:=(f.kept 40 (by decide) (by decide)).trans hot.role
  obtain ⟨z,c,g⟩:=runUpRun sc u m 39 40 18 1 (by decide) (by unfold guard;decide)
    (by decide) (by decide)
  rw [tip] at c g
  rw [role,Nat.mul_one] at g
  let y:=setI z 18 (z.index 18+1)
  have l : Runs sc u (block [.inc 18]) z y 1:=straight sc u z _
  have keep (i : Nat) (e : i≠11 ∧ i≠18 ∧ i≠38 ∧ i≠39) : y.index i=x.index i:=by
    unfold y
    rw [set_ne _ _ (by omega),g.kept _ (by omega) (by omega)]
    simp only [m,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact f.kept _ (by omega) (by omega)
  refine ⟨y,(((b.seq p).seq c).seq l).mono (by unfold markerFee;omega),
    ⟨fun _ e=>keep _ (by omega),g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩,
    ⟨(keep _ (by decide)).trans hot.tag,
      (keep _ (by decide)).trans hot.left,
      (keep _ (by decide)).trans hot.right,
      (keep _ (by decide)).trans hot.zero,
      (keep _ (by decide)).trans hot.stop,
      (keep _ (by decide)).trans hot.role,
      (keep _ (by decide)).trans hot.target,
      (keep _ (by decide)).trans hot.base,
      (keep _ (by decide)).trans hot.endAt⟩,
    ?_,g.out⟩
  unfold y;rw [set_eq,g.kept _ (by decide) (by decide),tip]

#print axioms recallRun
#print axioms markerRun

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
