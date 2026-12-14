import PortChartGaugeForgeSweep

/-! Construct the untouched raw option-code mirror, before the two reversible swaps. Address and donor loading are both linear-time. -/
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
open PortSignedCap (Advanced)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
set_option linter.unusedSectionVars false

namespace Forge
open PortArm (Slots)
open PortRoster.Stem (encode)
variable {func : Nat→Nat}

def one := block [.get 36 30] ;;ₚ block [.save 31 36,.save 32 31,.inc 30,.inc 31,.inc 32]
def all := loop (.le 34 30) one

theorem raw (i : Nat) : decode 1 i=i:=by unfold decode;split <;>omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem copyOne (sc : Scalars P) (u : Input F P)
    (tag : x.index 30=T) (cur : x.index 31=L) (dest : x.index 32=D)
    (lo : 49≤L) (high : L<D) :
    ∃y,Runs sc u one x y 6 ∧ Painted x y T L D 1 1 := by
  let v:=setI x 36 (x.index (x.index 30))
  have s : Runs sc u (block [.get 36 30]) x v 1:=straight sc u x _
  have c : v.index 31=L:=cur
  have d : v.index 32=D:=dest
  have a : v.index 30=T:=tag
  have r : v.index 36=decode 1 (x.index T):=by unfold v;rw [set_eq,tag,raw]
  let y:=setI (setI (setI (setI (setI v L (v.index 36)) D L) 30 (T+1)) 31 (L+1)) 32 (D+1)
  have p : Runs sc u (block [.save 31 36,.save 32 31,.inc 30,.inc 31,.inc 32]) v y 5 := by
    have k : after sc v [.save 31 36,.save 32 31,.inc 30,.inc 31,.inc 32]=y := by
      simp [after,act,setI,put,a,c,d,y,show 32≠L by omega,show 31≠L by omega,
        show 30≠L by omega,show 30≠D by omega,show 31≠D by omega,show 32≠D by omega]
    rw [←k];exact straight sc u v _
  refine ⟨y,s.seq p,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · intro i l
    have : i=0:=by omega
    subst i;unfold y
    simp only [Nat.add_zero]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_ne _ _ (by omega),set_eq,r]
  · intro i l
    have : i=0:=by omega
    subst i;unfold y
    simp only [Nat.add_zero]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  · intro i l m n
    unfold y
    unfold cold at l
    repeat rw [set_ne _ _ (by omega)]
  · unfold y;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq]
  · unfold y;rw [set_ne _ _ (by decide),set_eq]
  unfold y;rw [set_eq]


theorem copyAll (sc : Scalars P) (u : Input F P)
    (tag : x.index 30=T) (cur : x.index 31=L) (dest : x.index 32=D)
    (stop : x.index 34=T+d) (lo : 49≤T) (room : T+d≤L) (high : L+d≤D) :
    ∃y,Runs sc u all x y (8*d+1) ∧ Painted x y T L D 1 d := by
  induction d generalizing x T L D with
  | zero=>
    have t : test x (.le 34 30):=by rw [test,tag,stop];omega
    exact ⟨x,Runs.stop sc u t one,by simp,by simp,fun _ _ _ _=>rfl,tag,cur,dest,rfl,rfl,rfl⟩
  | succ d ih=>
    have t : ¬test x (.le 34 30):=by rw [test,tag,stop];omega
    obtain ⟨v,b,g⟩:=copyOne sc u tag cur dest (by omega) (by omega)
    have s : v.index 34=T+1+d:=by
      rw [g.keep _ (by unfold cold;decide) (by omega) (by omega),stop];omega
    obtain ⟨y,r,f⟩:=ih g.tag g.left g.right s (by omega) (by omega) (by omega)
    exact ⟨y,(Runs.again t b r).mono (by omega),g.join f lo (by omega) (by omega)⟩

#print axioms copyAll
end Forge

end Repair

end Files
end Yard
end Trim
end PortGauge
