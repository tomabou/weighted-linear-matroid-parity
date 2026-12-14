import PortMaskScan
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The old and replacement strips are separated by a single
instruction, changing the stop pointer to the stored end value. -/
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
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}
variable {f' : Nat→Gate Nat}

def walk := (scan false ;;ₚ block [.mov 48 36]) ;;ₚ scan true

theorem Head.advance (q : Head N M T U n J J E x) :
    Head N M T U n J E E (setI x 48 (x.index 36)) :=
  ⟨q.size,q.work,q.link,q.done,q.role,q.map,q.cursor,q.done⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem walkRun (sc : Scalars P) (u : Input F P)
    (a : House N M T U n w X Y x) (q : Head N M T U n B J E x)
    (lo : T+2*N≤B) (hi : E≤D) (mid : J=B+7*keys.length) (last : E=J+7*L.length)
    (d : drafts N n w x B D (keys++L))
    (old : ∀k∈keys,Models w n X Y false k (f k)) (new : ∀k∈L,Models w n X Y true k (f' k)) :
    ∃y,Runs sc u walk x y (amount N (keys++L).length+2) ∧
       Edit N M B E D (D+N*(keys++L).length) x y ∧
       full N M y B D (keys.map f) ∧ full N M y J (D+N*keys.length) (L.map f') := by
  have bot:=a.lo
  have mid₀:=a.mid
  have bank:=a.bank
  obtain ⟨p,r⟩:=d.split
  obtain ⟨v,o,e,g,b⟩:=scanRun sc u a q lo (by omega) mid p old
  let z:=setI v 48 (v.index 36)
  have unchanged (i : Nat) (l : i<11 ∨ i=22 ∨ 49≤i) : z.index i=v.index i :=
    set_ne _ _ (by omega)
  have before : Edit N M B J D (D+N*keys.length) x z :=
    ⟨fun i h l r t=>(unchanged _ h).trans (e.keep _ h l r t),e.field,e.val,e.res⟩
  rw [←mid] at r
  have next : drafts N n w z J (D+N*keys.length) L := r.keep
    (fun i l h=>before.keep _ (by omega) (by omega) (by omega) (by omega))
    (fun i l h=>before.keep _ (by omega) (by omega) (by omega) (by omega))
  obtain ⟨y,y₀,p₀,_,c⟩:=scanRun sc u (before.house a lo (by omega)) g.advance (by omega)
    (by omega) last next new
  have all := before.join p₀ (by omega) (by omega) (by omega) (by omega)
  refine ⟨y,((o.seq (straight sc u v [.mov 48 36])).seq y₀).mono ?_,?_,?_,c⟩
  · change amount _ _+1+amount _ _≤_
    unfold amount;rw [List.length_append,Nat.add_mul];omega
  · rw [List.length_append,Nat.mul_add,←Nat.add_assoc];exact all
  apply b.keep
  · rw [List.length_map]
    intro i l h
    exact (p₀.keep _ (by omega) (by omega) (by omega) (by omega)).trans (unchanged _ (by omega))
  rw [List.length_map]
  intro i l h
  exact (p₀.keep _ (by omega) (by omega) (by omega) (by omega)).trans (unchanged _ (by omega))

#print axioms walkRun
end Masks
end PortTwin
