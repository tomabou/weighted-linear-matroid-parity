import PortChartGaugeTrimCell

/-! A charged N-cell strip pass reading the current card's actual mask address. Each round reads exactly one liveness bit and exactly one old bit or zero. -/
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

theorem slots.after (s : slots x M N ys) (p : Patch x y R V) (lo : 49≤M)
    (sep : M+N≤R) : slots y M N ys :=
  fun i h=>(p.high (by omega) (by omega)).trans (s _ h)

def prep : List Atom := [.mov 27 35,.inc 27,.inc 27,.inc 27,.get 27 27,.lit 28 0,.mov 29 24]
def lane := block prep ;;ₚ loop (.le 1 28) step ;;ₚ Replay.many 35 7
def laneFee (N : Nat) := 7+(N*11+1+7)

structure Prefix (x y : Ctrl F P) (ys : List Nat) (H : Nat→Bool) (M R J i : Nat) : Prop where
  patch : Patch x y R (R+i)
  count : y.index 28=i
  source : y.index 29=M+i
  target : y.index 27=R+i
  ptr : y.index 35=J
  data : ∀j<i,y.index (R+j)=(trim ys H j).toNat

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem prepRun (sc : Scalars P) (u : Input F P) (ys : List Nat) (H : Nat→Bool)
    (cur : x.index 35=J) (ptr : x.index (J+3)=R) (low : 49≤J) (start : x.index 24=M) :
    ∃ y,Runs sc u (block prep) x y 7 ∧ Prefix x y ys H M R J 0 := by
  let y := after sc x prep
  refine ⟨y,straight sc u x prep,⟨?_,rfl,rfl,rfl⟩,rfl,start,?_,cur,fun _ h=>False.elim (by omega)⟩
  · intro i h _
    unfold Form.fixed at h
    simp only [y,prep,after,act];repeat rw [set_ne _ _ (by omega)]
  simp [y,prep,after,act,setI,put,cur,show J+3≠27 by omega,ptr]

theorem laneRun (sc : Scalars P) (u : Input F P) (tab : slots x M N ys)
    (dim : x.index 1=N) (cur : x.index 35=J) (ptr : x.index (J+3)=R)
    (low : 49≤J) (start : x.index 24=M) (lo : 49≤M) (sep : M+N≤R)
    (data : ∀i<N,x.index (R+i)=(H i).toNat) :
    ∃ y,Runs sc u lane x y (laneFee N) ∧ Patch x y R (R+N) ∧
      y.index 35=J+7 ∧ ∀i<N,y.index (R+i)=(trim ys H i).toNat := by
  obtain ⟨v,p,h⟩ := prepRun sc u ys H cur ptr low start
  let I (i : Nat) (y : Ctrl F P) := Prefix x y ys H M R J i
  have go (i : Nat) (hi : i<N) (y : Ctrl F P) (g : I i y) :
      ¬test y (.le 1 28) ∧ ∃z,Runs sc u step y z 9 ∧ I (i+1) z := by
    have n : y.index 1=N := (g.patch.low (by omega) (by decide) (by decide)).trans dim
    have a : y.index (R+i)=(H i).toNat := (g.patch.high (by omega) (by omega)).trans (data _ hi)
    obtain ⟨z,q,r,d,c,src,j,v⟩ := stepRun sc u n (by omega) g.target g.source g.count hi a
      (tab.after g.patch lo sep)
    refine ⟨by rw [test,n,g.count];omega,z,q,
      g.patch.append r (by omega) (by omega),c,src,d,j.trans g.ptr,?_⟩
    intro k hk
    by_cases e : k=i
    · subst k;exact v
    rw [r.high (i:=R+k) (by omega) (by omega)]
    exact g.data _ (by omega)
  have stop (y : Ctrl F P) (g : I N y) : test y (.le 1 28) := by
    rw [test,g.patch.low (by omega) (by decide) (by decide),dim,g.count];omega
  obtain ⟨w,q,f⟩ := iterate I h go stop
  have k : Patch w (setI w 35 (w.index 35+7)) R (R+N) :=
    ⟨fun _ a _=>set_ne _ _ (by unfold Form.fixed at a;omega),rfl,rfl,rfl⟩
  refine ⟨_,p.seq (q.seq (Replay.manyRun sc u w 35 7)),f.patch.trans k,by rw [set_eq,f.ptr],?_⟩
  intro i m
  rw [set_ne _ _ (by omega),f.data _ m]

#print axioms laneRun
end Trim
end PortGauge
