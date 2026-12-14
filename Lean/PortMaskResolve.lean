import PortMaskModel
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Decode raw old endpoints or compute both prospective new names
from the actual integer identifier at the head of the gate card. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}
variable {freshen : Bool} {p₀ : Nat×Nat}

def fetch (freshen : Bool) :=
  block [.get 12 47,.mov 13 (if freshen then 26 else 34)] ;;ₚ hop 13 12 2
def reveal (freshen : Bool) := if freshen then block [.mov 14 13,.inc 14]
  else block [.get 15 13,.inc 13,.get 14 13,.mov 13 15]
def resolve (freshen : Bool) := fetch freshen ;;ₚ reveal freshen

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem fetchRun (sc : Scalars P) (u : Input F P)
    (q : Head N M T U n J E E₀ x) (key : x.index J=k)
    (freshen : Bool) :
    ∃ y,Runs sc u (fetch freshen) x y (5*k+4) ∧ Untouched x y 11 13 ∧
      y.index 13=(if freshen then 2*n else T+N)+2*k := by
  let a:=after sc x [.get 12 47,.mov 13 (if freshen then 26 else 34)]
  have k' : a.index 12=k := by simp [a,after,act,setI,put,q.cursor,key]
  have mode : a.index 13=(if freshen then 2*n else T+N) := by
    cases freshen
    · exact q.link
    exact q.size
  let y:=jumped a 13 2 (a.index 12)
  have h : Runs sc u (block [.get 12 47,.mov 13 (if freshen then 26 else 34)]) x a 2 :=
    straight sc u x _
  refine ⟨y,(h.seq (hopRun sc u a 13 12 2 (by decide) (by decide) (by decide))).mono ?_,
    ⟨?_,rfl,rfl,rfl⟩,?_⟩
  · rw [k'];omega
  · intro i e
    simp only [y,jumped,a,after,act];repeat rw [set_ne _ _ (by omega)]
  change a.index 13+a.index 12*2=_
  rw [mode,k'];omega

theorem resolveRun (sc : Scalars P) (u : Input F P)
    (a : Raw N T n w x) (q : Head N M T U n J E E₀ x) (key : x.index J=k)
    (valid : k+n<N/2) (freshen : Bool) :
    ∃ y,Runs sc u (resolve freshen) x y (5*N+8) ∧ Untouched x y 11 15 ∧
      y.index 13=(points w n freshen k).1 ∧ y.index 14=(points w n freshen k).2 := by
  obtain ⟨v,p,g,h⟩:=fetchRun sc u q key freshen
  have lo := a.lo
  cases freshen
  · change v.index 13=T+N+2*k at h
    obtain ⟨d,r⟩:=a.pair _ valid
    have d' := (g.same _ (by omega)).trans d
    have r' := (g.same _ (by omega)).trans r
    let y:=after sc v [.get 15 13,.inc 13,.get 14 13,.mov 13 15]
    have e : Runs sc u (reveal false) v y 4 := straight sc u v _
    refine ⟨y,(p.seq e).mono (by omega),⟨?_,g.field,g.val,g.res⟩,?_,?_⟩
    · intro i b
      simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
      exact g.same _ (by omega)
    · simp [y,after,act,setI,put,h,d',points]
    simp [y,after,act,setI,put,h,r',points,show T+N+2*k+1≠15 by omega,show T+N+2*k+1≠13 by omega]
  change v.index 13=2*n+2*k at h
  let y:=after sc v [.mov 14 13,.inc 14]
  have e : Runs sc u (reveal true) v y 2 := straight sc u v _
  refine ⟨y,(p.seq e).mono (by omega),⟨?_,g.field,g.val,g.res⟩,h,?_⟩
  · intro i b
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
    exact g.same _ (by omega)
  simp [y,after,act,setI,put,h,points]

#print axioms resolveRun
end Masks
end PortTwin
