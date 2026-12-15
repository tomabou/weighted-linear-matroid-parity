import PortChartGaugeReindexWrite

/-! A complete routed row, including zeros and protected previously written cells, by an ordinary guarded inner loop. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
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
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Reroll
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

def rowOps : List Atom := [.mov 28 25,.lit 30 0,.get 22 27]
def rowBegin := block rowOps
def rowEnd := block [.inc 27,.inc 29]
def row (t : Table) := rowBegin ;;ₚ loop (.le 1 30) (step t) ;;ₚ rowEnd
def rowFee (t : Table) (N w : Nat) := N*(toll t w+2)+6

variable [Field F]

structure Row (s : Store F) (N : Nat) (rmap cmap : Nat→Nat)
    (x y : Ctrl F P) (B i j : Nat) : Prop where
  stable : Stable x y B (B+j)
  row : y.index 22=rmap i
  dest : y.index 26=B+j
  src : y.index 27=x.index 27
  col : y.index 28=y.index 25+j
  next : y.index 29=x.index 29
  progress : y.index 30=j
  done : ∀k<j,y.field (B+k)=chart s N rmap cmap i k

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem first (sc : Scalars P) (u : Input F P) (s : Store F) (maps : Maps x N rmap cmap)
    (cur : x.index 26=B) (src : x.index 27=x.index 24+i) (hi : i<N) :
    ∃ z,Runs sc u rowBegin x z 3 ∧ Row s N rmap cmap x z B i 0 := by
  let z := after sc x rowOps
  have low := maps.rlo
  refine ⟨z,straight sc u x rowOps,⟨?_,fun _ _ _=>rfl,rfl,rfl⟩,?_,cur,rfl,rfl,rfl,rfl,fun _ h=>False.elim (by omega)⟩
  · intro k h;unfold protectedAt at h
    simp only [z,rowOps,after,act];repeat rw [set_ne _ _ (by omega)]
  simp [z,rowOps,after,act,setI,put,src,show x.index 24+i≠28 by omega,
    show x.index 24+i≠30 by omega,maps.rows _ hi]

theorem loopNext (sc : Scalars P) (b : Live t u s x) (maps : Maps x (physical u.n) rmap cmap)
    (free : x.index 2≤B) (hj : j<physical u.n) (r : Row s (physical u.n) rmap cmap x y B i j) :
    ¬test y (.le 1 30) ∧ ∃ z,Runs sc u (step t) y z (toll t (width u.n)) ∧
      Row s (physical u.n) rmap cmap x z B i (j+1) := by
  have d := dimensions b
  have dim : y.index 1=physical u.n := (r.stable.regs _ (by unfold protectedAt;decide)).trans d.2.2.2.1
  have z := r.stable.regs 2 (by unfold protectedAt;decide)
  obtain ⟨m,p,f,raw,dst,src,col,next,pr,dat⟩ :=
    stepRun sc (r.stable.live b free) (maps.move r.stable) r.dest (by omega) r.row r.col hj
  have atB : 3≤B := by omega
  refine ⟨by rw [test,dim,r.progress];omega,m,p,r.stable.extend f (by omega) (by omega),
    raw.trans r.row,dst,src.trans r.src,?_,next.trans r.next,by rw [pr,r.progress],?_⟩
  · rw [col,r.col,f.regs _ (by unfold protectedAt;decide)];omega
  intro k hk
  by_cases e : k=j
  · subst k;exact dat
  rw [f.field _ (by omega) (by omega)]
  exact r.done k (by omega)

theorem rowRun (sc : Scalars P) (b : Live t u s x) (maps : Maps x (physical u.n) rmap cmap)
    (cur : x.index 26=B) (free : x.index 2≤B)
    (src : x.index 27=x.index 24+i) (hi : i<physical u.n) :
    ∃ y,Runs sc u (row t) x y (rowFee t (physical u.n) (width u.n)) ∧
      Stable x y B (B+physical u.n) ∧ y.index 26=B+physical u.n ∧
      y.index 27=x.index 27+1 ∧ y.index 29=x.index 29+1 ∧
      ∀j<physical u.n,y.field (B+j)=chart s (physical u.n) rmap cmap i j := by
  obtain ⟨v,p,g⟩ := first sc u s maps cur src hi
  let I (j : Nat) (y : Ctrl F P) := Row s (physical u.n) rmap cmap x y B i j
  have stop (y : Ctrl F P) (r : I (physical u.n) y) : test y (.le 1 30) := by
    have d : x.index 1=physical u.n := b.live.factors.dim
    rw [test,r.stable.regs _ (by unfold protectedAt;decide),r.progress,d];omega
  obtain ⟨m,q,h⟩ := iterate I g (fun _ l _ r=>loopNext sc b maps free l r) stop
  let y := setI (setI m 27 (m.index 27+1)) 29 (m.index 29+1)
  have r : Runs sc u rowEnd m y 2 := straight sc u m [.inc 27,.inc 29]
  have e : Stable m y B (B+physical u.n) := by
    refine ⟨?_,fun _ _ _=>rfl,rfl,rfl⟩;intro k a;unfold protectedAt at a
    unfold y;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  exact ⟨y,(p.seq (q.seq r)).mono (by unfold rowFee;omega),h.stable.trans e,h.dest,
    congrArg (·+1) h.src,congrArg (·+1) h.next,h.done⟩

#print axioms rowRun
end Reroll
end PortGauge

