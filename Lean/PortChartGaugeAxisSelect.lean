import PortChartGaugeAxisPush

/-! Check membership of an old label against the installed raw walk by literal indexed comparison, even when a label equals N. Each call charges a complete walk scan. -/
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

namespace Axis
open PortChart.Replay (many manyRun)
open Form (write writeRun)
open Backup (tape)
variable {a₀ : Nat} {ds : List Nat} {o : Nat} {tag side : Bool}

def gather := block [.get 28 36,.inc 36,.inc 36,.inc 36,.mov 29 14,.mov 31 28,.inc 31]
def examine (tag : Bool) := gather ;;ₚ Reroll.search true ;;ₚ choose tag

structure Walk (x : Ctrl F P) (K : Nat) (ys : List Nat) : Prop where
  tape : Raw x K ys
  low : 49≤K
  first : x.index 14=K
  endAt : x.index 15=K+ys.length

theorem Walk.keep (a : Walk x K ys) (f : Patch x y X E) (sep : K+ys.length≤X) :
    Walk y K ys := by
  have lo := a.low
  exact ⟨rawMove a.tape (fun _ l h=>f.high (by omega) (by omega)),lo,
    (f.low (by omega) (by decide) (by decide)).trans a.first,
    (f.low (by omega) (by decide) (by decide)).trans a.endAt⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem gatherRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (src : x.index 36=B) (raw : x.index B=i) :
    ∃ z,Runs sc u gather x z 7 ∧ Patch x z X X ∧
      z.index 36=B+3 ∧ z.index 37=x.index 37 ∧ z.index 27=x.index 27 ∧
      z.index 28=i ∧ z.index 29=x.index 14 ∧ z.index 31=i+1 := by
  let z := after sc x [.get 28 36,.inc 36,.inc 36,.inc 36,.mov 29 14,.mov 31 28,.inc 31]
  refine ⟨z,straight sc u x _,⟨?_,rfl,rfl,rfl⟩,?_,rfl,rfl,?_,rfl,?_⟩
  · intro j h _;unfold Form.fixed at h
    simp only [z,after,act];repeat rw [set_ne _ _ (by omega)]
  · change x.index 36+3=B+3;rw [src]
  · change x.index (x.index 36)=i;rw [src,raw]
  change x.index (x.index 36)+1=i+1;rw [src,raw]

theorem examineRun (sc : Scalars P) (u : Input F P) (tag : Bool)
    (walk : Walk x K ys) (out : x.index 27=X)
    (src : x.index 36=B) (raw : x.index B=i) (sep : K+ys.length≤X) :
    ∃ y,Runs sc u (examine tag) x y (7*ys.length+13) ∧
      Sent x y X (candidate tag ys i) ∧ y.index 36=B+3 ∧ y.index 37=x.index 37 := by
  have floor := walk.low
  obtain ⟨m,p,f,s,g,d,id,init,base⟩ := gatherRun sc u x (X:=X) src raw
  have w := walk.keep f sep
  obtain ⟨v,q,r,a⟩ := Reroll.searchRun sc u true w.tape w.low id (init.trans walk.first) w.endAt
  rw [base] at a
  obtain ⟨y,j,written,tail,stop⟩ := chooseRun sc u tag ((r.same _ (by decide : 27<29 ∨ 33<27)).trans
    (d.trans out)) ((r.same _ (by decide)).trans id) a (by omega)
  exact ⟨y,(p.seq (q.seq j)).mono (by omega),Sent.prefix (f.trans (r.patch _ _)) written,
    tail.trans ((r.same _ (by decide)).trans s),stop.trans ((r.same _ (by decide)).trans g)⟩

#print axioms examineRun

end Axis
end Trim
end PortGauge
