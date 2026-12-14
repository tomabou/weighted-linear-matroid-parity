import PortChartGaugeFileExchange

/-! Wire each descriptor to its current block mirror by following a bounded number of pointers. The scan does not rely on dense logical labels. -/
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

def locateMask := block [.get 35 33] ;;ₚ Replay.many 35 5
def traverseOps : List Atom := [.get 35 35,.get 35 35,.get 35 35,.inc 33,.save 33 35]
def follow := (locateMask ;;ₚ block traverseOps) ;;ₚ Replay.many 33 3
def each := loop (.le 34 33) follow

def trace (x : Ctrl F P) (j : Nat) := x.index (x.index (x.index (x.index j+5)))
def clear (x : Ctrl F P) (A B j : Nat) :=
  let m := x.index j+5
  let p := x.index m
  let q := x.index p
  49≤m ∧ (m<A ∨ B≤m) ∧ 49≤p ∧ (p<A ∨ B≤p) ∧ 49≤q ∧ (q<A ∨ B≤q)
def fresh (i : Nat) := i≠33 ∧ i≠35
def flags (D d i : Nat) := ∃j,j<d ∧ i=D+4*j+1

structure Followed (x y : Ctrl F P) (D d : Nat) : Prop where
  exact : ∀i,i<d → y.index (D+4*i+1)=trace x (D+4*i)
  rest : ∀i,fresh i → ¬flags D d i → y.index i=x.index i
  walk : y.index 33=D+4*d
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Followed.rescan (f : Followed x y D 1) (lo : 49≤D)
    (g : clear x D E i) (ll : D+4≤i) (stop : i<E) :
    trace y i=trace x i ∧ clear y (D+4) E i := by
  unfold clear at g
  dsimp only at g
  have q:=f.rest i (by unfold fresh;omega) (by unfold flags;omega)
  have j:=f.rest (x.index i+5) (by unfold fresh;omega) (by unfold flags;omega)
  have k:=f.rest (x.index (x.index i+5)) (by unfold fresh;omega) (by unfold flags;omega)
  have e:=f.rest (x.index (x.index (x.index i+5))) (by unfold fresh;omega) (by unfold flags;omega)
  constructor
  · unfold trace;rw [q,j,k,e]
  unfold clear
  dsimp only
  rw [q,j,k];omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem followRun (sc : Scalars P) (u : Input F P)
    (p : x.index 33=D) (lo : 49≤D) (h : clear x D E D) :
    ∃y,Runs sc u follow x y 14 ∧ Followed x y D 1 := by
  let v:=setI (setI x 35 (x.index D)) 35 (x.index D+5)
  have r : Runs sc u locateMask x v 6:=by
    let g:=setI x 35 (x.index (x.index 33))
    have a : Runs sc u (block [.get 35 33]) x g 1:=straight sc u x _
    have t:=a.seq (Replay.manyRun sc u g 35 5)
    unfold g at t
    rw [set_eq,p] at t
    exact t
  let m:=x.index D+5
  let j:=x.index m
  let k:=x.index j
  have l : 49≤m ∧ 49≤j ∧ 49≤k:=⟨h.1,h.2.2.1,h.2.2.2.2.1⟩
  let y:=setI (setI (setI (setI (setI v 35 j) 35 k) 35 (x.index k)) 33 (D+1)) (D+1) (x.index k)
  have p₀ : Runs sc u (block traverseOps) v y 5:=by
    have e : after sc v traverseOps=y:=by
      have z : v.index 33=D:=by unfold v;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),p]
      have a : v.index (v.index 35)=j:=by
        unfold v;rw [set_eq,set_ne _ _ (by change m≠35;omega),set_ne _ _ (by change m≠35;omega)]
      have b : v.index j=k:=by unfold v;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
      have c : v.index k=x.index k:=by unfold v;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
      simp only [after,traverseOps,act,a,set_eq,set_ne _ _ (show j≠35 by omega),b,
        set_ne _ _ (show k≠35 by omega),c,set_ne _ _ (show 33≠35 by decide),z,
        set_ne _ _ (show 35≠33 by decide)]
      rfl
    rw [←e];exact straight sc u v _
  refine ⟨_,(r.seq p₀).seq (Replay.manyRun sc u y 33 3),?_,?_,?_,rfl,rfl,rfl⟩
  · intro i e; have : i=0:=by omega
    subst i;unfold y
    simp only [Nat.mul_zero,Nat.add_zero]
    rw [set_ne _ _ (by omega),set_eq];rfl
  · intro i a b
    have : i≠D+1:=fun z=>b ⟨0,by decide,by omega⟩
    unfold fresh at a
    unfold y v
    repeat rw [set_ne _ _ (by omega)]
  unfold y
  rw [set_eq,set_ne _ _ (by omega),set_eq]

#print axioms followRun

end Repair

end Files
end Yard
end Trim
end PortGauge
