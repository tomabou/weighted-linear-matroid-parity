import PortChartGaugeDropSeek

/-! Verified four-word left shift of an overlapping descriptor suffix. Prefix addresses and all price cells are unchanged. -/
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

namespace Remove
variable {c r₁ e b' at₁ bound delta : Nat}

def move : List Atom := [.get 31 26,.save 27 31,.inc 26,.inc 27]
def drain := loop (.le 40 26) (block move)
def align := block [.mov 27 26] ;;ₚ Replay.many 26 4
def erase := (seek ;;ₚ align) ;;ₚ drain

structure Shifted (x y : Ctrl F P) (D c : Nat) : Prop where
  slot : y.index 27=D+c
  row : ∀i,i<c→y.index (D+i)=x.index (D+i+4)
  keep : ∀i,i<26 ∨ 32<i→i<D∨D+c≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem drainRun (sc : Scalars P) (u : Input F P) (lo : 49≤D)
    (left : x.index 27=D) (right : x.index 26=D+4) (stop : x.index 40=D+c+4) :
    ∃ y,Runs sc u drain x y (6*c+1) ∧ Shifted x y D c := by
  induction c generalizing D x with
  | zero=>
    have done : test x (.le 40 26):=by rw [test,stop,right];omega
    exact ⟨x,Runs.stop sc u done _,left,fun _ h=>False.elim (by omega),
      fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | succ c ih=>
    have active : ¬test x (.le 40 26):=by rw [test,stop,right];omega
    let z:=after sc x move
    have r : Runs sc u (block move) x z 4:=straight sc u x _
    have l₁ : z.index 27=D+1:=by
      simp [z,move,after,act,setI,put,left,show 27≠D by omega]
    have r₁ : z.index 26=D+1+4:=by
      simp [z,move,after,act,setI,put,left,right,show 26≠D by omega]
    have eq (i : Nat) (q : i<26 ∨ 32<i) (j : i≠D) : z.index i=x.index i:=by
      simp [z,move,after,act,setI,put,left,j,show i≠31 by omega,
        show i≠26 by omega,show i≠27 by omega]
    have e : z.index D=x.index (D+4):=by
      simp [z,move,after,act,setI,put,left,right,show D≠27 by omega,show D≠26 by omega]
    obtain ⟨y,g,h⟩:=ih (by omega) l₁ r₁
      (by rw [eq _ (by omega) (by omega),stop];omega)
    refine ⟨y,(Runs.again active r g).mono (by omega),
      ⟨by rw [h.slot];omega,?_,?_,h.field,h.val,h.res⟩⟩
    · intro i bound
      cases i with
      | zero=>
        rw [Nat.add_zero,h.keep _ (by omega) (by omega),e]
      | succ i=>
        rw [show D+i.succ=D+1+i by omega,h.row _ (by omega),eq _ (by omega) (by omega)]
    intro i p outside
    exact (h.keep _ p (by omega)).trans (eq _ p (by omega))

theorem eraseRun (sc : Scalars P) (u : Input F P) (p : occurs x D d B)
    (start : x.index 26=D) (low : 49≤D) (target : x.index 28=B)
    (ready : x.index 32=0) (one : x.index 33=1)
    (stop : x.index 40=D+4*d+4*c+4) :
    ∃ y,Runs sc u erase x y (10*d+24*c+17) ∧ Shifted x y (D+4*d) (4*c) := by
  obtain ⟨z,s,g,k⟩:=seekRun sc u p start low target ready one
  let m:=setI z 27 (z.index 26)
  let n:=setI m 26 (m.index 26+4)
  have a : Runs sc u align z n 5:=(straight sc u z [.mov 27 26]).seq (Replay.manyRun sc u m 26 4)
  have eq (i : Nat) (h : i<26 ∨ 32<i) : n.index i=x.index i:=by
    unfold n m
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),g.same _ h]
  have l : n.index 27=D+4*d:=by unfold n m;rw [set_ne _ _ (by decide),set_eq,k]
  have r : n.index 26=D+4*d+4:=by unfold n m;rw [set_eq,set_ne _ _ (by decide),k]
  obtain ⟨y,b,e⟩:=drainRun sc u (c:=4*c) (by omega) l r ((eq _ (by decide)).trans stop)
  refine ⟨y,((s.seq a).seq b).mono (by omega),⟨e.slot,?_,?_,
    e.field.trans g.field,e.val.trans g.val,e.res.trans g.res⟩⟩
  · intro i h
    exact (e.row _ h).trans (eq _ (by omega))
  exact fun i h b=>(e.keep i h b).trans (eq _ h)

#print axioms drainRun
#print axioms eraseRun
end Remove

end Repair

end Files
end Yard
end Trim
end PortGauge
