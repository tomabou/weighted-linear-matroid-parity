import PortSeedInspect
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Only offsets 4,5,6 are mutable; a whole deck can be completed
before any field entry is changed. -/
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

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}


def stamp : List Atom := [.inc 47,.inc 47,.inc 47,.inc 47,
  .save 47 14,.inc 47,.save 47 16,.inc 47,.save 47 27,.inc 47]
def step := inspect ;;ₚ block stamp
def walk := loop (.le 48 47) step
def cost (N d : Nat) := d*(31*N+29)+1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem stampRun (sc : Scalars P) (u : Input F P) (h : State N M P₀ J E x xs)
    (c : Bare N M A E x p J) (sel : Selected p (a.src p.row) (m (a.src p.row)) xs)
    (i : x.index 14=a.src p.row) (j : x.index 16=m (a.src p.row)) :
    ∃ y, Runs sc u (block stamp) x y 10 ∧ Frame N M J (J+7) x y ∧
      State N M P₀ (J+7) E y xs ∧ Bare N M A E y p J ∧ Card N M A y a m p J := by
  let y := after sc x stamp
  have lo := h.floor
  have mid := h.rest
  have high := h.high
  have room := c.room
  have keep (k : Nat) (l : k≠47) (d : k<J+4 ∨ J+7≤k) : y.index k=x.index k := by
    have a : k≠J+4 := by omega
    have b : k≠J+5 := by omega
    have c : k≠J+6 := by omega
    simp [y,stamp,after,act,setI,put,h.cursor,l,a,b,c,show 47≠J+4 by omega,
      show 47≠J+5 by omega,show 47≠J+6 by omega]
  have frame : Frame N M J (J+7) x y :=
    ⟨fun k a _ b=>keep k (by omega) (by omega),rfl,rfl,rfl⟩
  have next : y.index 47=J+7 := by
    simp [y,stamp,after,act,setI,put,h.cursor,show 47≠J+4 by omega,
      show 47≠J+5 by omega,show 47≠J+6 by omega]
  have v : Bare N M A E y p J := c.keep (fun k a b=>keep k (by omega) (by omega))
  refine ⟨y,straight sc u x stamp,frame,h.move frame (by omega) next
    ((keep _ (by decide) (by omega)).trans h.scratch),v,v.fill sel h.bounded ?_ ?_ ?_⟩
  · simp [y,stamp,after,act,setI,put,h.cursor,show 47≠J+4 by omega,
      show 47≠J+5 by omega,show J+4≠47 by omega,i]
  · simp [y,stamp,after,act,setI,put,h.cursor,show 47≠J+4 by omega,
      show 47≠J+5 by omega,show J+5≠47 by omega,show 16≠J+4 by omega,j]
  · simp [y,stamp,after,act,setI,put,h.cursor,show 47≠J+4 by omega,
      show 47≠J+5 by omega,show J+6≠47 by omega,show 27≠J+4 by omega,show 27≠J+5 by omega,h.scratch]

theorem stepRun (sc : Scalars P) (u : Input F P) (h : State N M P₀ J E x xs)
    (c : Bare N M A E x p J) (sel : Selected p (a.src p.row) (m (a.src p.row)) xs)
    (short : xs.length≤N) :
    ∃ y, Runs sc u step x y (31*N+27) ∧ Frame N M J (J+7) x y ∧
      State N M P₀ (J+7) E y xs ∧ Bare N M A E y p J ∧ Card N M A y a m p J := by
  have low := h.floor
  have mid := h.rest
  have high := h.high
  obtain ⟨v,e,f,q,i,j⟩ := inspectRun sc u h c sel short
  obtain ⟨y,r,w,d⟩ := stampRun sc u q (c.keep (fun k a _=>f.keep k (by omega)
    (by omega) (by omega))) sel i j
  exact ⟨y,(e.seq r).mono (by omega),f.trans w (by omega) (by omega),d⟩

#print axioms stampRun
#print axioms stepRun
end Seed
end PortTwin
