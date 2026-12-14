import PortChartGaugeYardRun

/-! A counted one-way copy of old index masks into the new ordered bank. The same instruction fragment with a literal zero source initializes the dormant link table. -/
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

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}

def writeBit (copy : Bool) : Atom := if copy then .get 40 37 else .lit 40 0
def stamp (copy : Bool) := block [writeBit copy] ;;ₚ block [.save 38 40,.inc 37,.inc 38,.inc 39]
def trip (copy : Bool) := loop (.le 1 39) (stamp copy)
def bit (x : Ctrl F P) (copy : Bool) (M j : Nat) :=
  if copy then x.index (M+j) else 0

structure Trip (copy : Bool) (x y : Ctrl F P) (M D i : Nat) : Prop where
  dst : y.index 38=D+i
  src : y.index 37=M+i
  count : y.index 39=i
  data : ∀j<i,y.index (D+j)=bit x copy M j
  keep : ∀j,j<37 ∨ 40<j → j<D ∨ D+i≤j → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem stampRun (sc : Scalars P) (u : Input F P)
    (sep : 49≤M) (room : M+N≤D) (low : i<N)
    (p : Trip copy x y M D i) :
    ∃z,Runs sc u (stamp copy) y z 5 ∧ Trip copy x z M D (i+1) := by
  let v := setI y 40 (bit x copy M i)
  have one : Runs sc u (block [writeBit copy]) y v 1 := by
    cases copy
    · exact straight sc u y [.lit 40 0]
    have found : y.index (y.index 37)=x.index (M+i) := by
      rw [p.src,p.keep _ (by omega) (by omega)]
    unfold v bit
    rw [←found]
    exact straight sc u y [.get 40 37]
  let z := after sc v [.save 38 40,.inc 37,.inc 38,.inc 39]
  have last : Runs sc u (block [.save 38 40,.inc 37,.inc 38,.inc 39]) v z 4 :=
    straight sc u _ _
  have d : v.index 38=D+i := p.dst
  have r : v.index 37=M+i := p.src
  have c : v.index 39=i := p.count
  have f (j : Nat) (g : j<37 ∨ 40<j) (l : j≠D+i) : z.index j=y.index j := by
    simp only [z,after,act,d]
    repeat rw [set_ne _ _ (by omega)]
  have run : Runs sc u (stamp copy) y z 5 := one.seq last
  refine ⟨z,run,⟨?_,?_,?_,?_,?_,p.field,p.val,p.res⟩⟩
  · simp [z,after,act,setI,put,d,show 38≠D+i by omega,Nat.add_assoc]
  · simp [z,after,act,setI,put,d,r,show 37≠D+i by omega,Nat.add_assoc]
  · simp [z,after,act,setI,put,d,c,show 39≠D+i by omega]
  · intro j m
    by_cases e : j=i
    · subst j
      have k : v.index 40=bit x copy M i:=set_eq _ _ _
      simp [z,after,act,setI,put,d,k,show D+i≠39 by omega,show D+i≠38 by omega,show D+i≠37 by omega]
    exact (f _ (by omega) (by omega)).trans (p.data _ (by omega))
  intro j h b
  exact (f _ h (by omega)).trans (p.keep _ h (by omega))

theorem tripRun (sc : Scalars P) (u : Input F P) (copy : Bool)
    (sep : 49≤M) (room : M+N≤D) (dim : x.index 1=N)
    (cur : x.index 37=M) (dst : x.index 38=D) (count : x.index 39=0) :
    ∃y,Runs sc u (trip copy) x y (N*7+1) ∧ Trip copy x y M D N := by
  apply iterate (n:=N) (k:=5) (d:=.le 1 39) (body:=stamp copy)
    (fun i y=>Trip copy x y M D i)
  · exact ⟨dst,cur,count,fun _ h=>False.elim (by omega),fun _ _ _=>rfl,rfl,rfl,rfl⟩
  · intro i low y f
    exact ⟨by rw [test,f.keep _ (by decide) (by omega),dim,f.count];omega,
      stampRun sc u sep room low f⟩
  intro y f
  rw [test,f.keep _ (by decide) (by omega),dim,f.count];omega

#print axioms tripRun

end Ink

end Yard
end Trim
end PortGauge
