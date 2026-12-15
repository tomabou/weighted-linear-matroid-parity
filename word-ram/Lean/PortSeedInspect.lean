import PortSeedBare
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Construct the mask, scan actual old matching pointers, and
recover donor labels for a single gate. -/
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


def peek : List Atom := [.mov 41 47,.inc 41,.inc 41,.get 28 41,.inc 41,.get 37 41,.mov 38 27,.lit 39 0]
def inspect := ((block peek ;;ₚ PortGauge.Deck.copy) ;;ₚ seek) ;;ₚ unpack

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem peekRun (sc : Scalars P) (u : Input F P) (a : State N M P₀ J E x xs)
    (c : Bare N M A E x p J) :
    ∃ y, Runs sc u (block peek) x y 8 ∧ Untouched x y 28 41 ∧
      Source M N (x.index (J+3)) (inside p) (!p.tipRow) y := by
  let y := after sc x peek
  have safe := a.floor
  have room := a.rest
  have lo := c.low
  have hi := c.room
  have bot := c.first
  have f : Untouched x y 28 41 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k h
    simp only [y,peek,after,act];repeat rw [set_ne _ _ (by omega)]
  refine ⟨y,straight sc u x peek,f,by omega,by omega,(f.same _ (by decide)).trans a.dim,?_,?_,?_,?_,?_⟩
  · simp [y,peek,after,act,setI,put,a.cursor,show J+2≠41 by omega,c.mode]
  · simp [y,peek,after,act,setI,put,a.cursor,show J+3≠41 by omega,show J+3≠28 by omega]
  · exact a.scratch
  · rfl
  intro i l
  exact (f.same _ (by omega)).trans (c.source i l)

theorem inspectRun (sc : Scalars P) (u : Input F P) (h : State N M P₀ J E x xs)
    (c : Bare N M A E x p J) (sel : Selected p i j xs) (short : xs.length≤N) :
    ∃ y, Runs sc u inspect x y (31*N+17) ∧ Frame N M J J x y ∧ State N M P₀ J E y xs ∧
      y.index 14=i ∧ y.index 16=j := by
  have lo := h.floor
  have mid := h.rest
  have high := h.high
  obtain ⟨a,load,g,src⟩ := peekRun sc u h c
  obtain ⟨b,copy,d⟩ := PortGauge.Deck.copyRun sc u src
  have keep (k : Nat) (l : k<28 ∨ 44<k) (r : k<M ∨ M+N≤k) :
      b.index k=x.index k := (d.patch.keep _ (by omega) r).trans (g.same _ (by omega))
  have bits (e : Nat×Nat) (mem : e∈xs) : points M p b e.1 e.2 := by
    obtain ⟨i,j⟩ := h.bounded _ mem
    exact ⟨by rw [d.data _ i,restored],by rw [d.data _ j,restored]⟩
  obtain ⟨z,scan,f,hit⟩ := seekRun (x:=b) (M:=M) sc u lo (by omega)
    ((keep _ (by decide) (by omega)).trans h.first)
    ((keep _ (by decide) (by omega)).trans h.last)
    (h.data.keep (fun k l r=>keep k (by omega) (by omega))) bits sel
  have m : z.index 27=M := (f.same _ (by decide)).trans ((keep _ (by decide) (by omega)).trans h.scratch)
  obtain ⟨y,endRun,v,i',j'⟩ := unpackRun sc u m hit
  have eq (k : Nat) (l : k<11 ∨ 45≤k) (r : k<M ∨ M+N≤k) : y.index k=x.index k :=
    (v.same _ (by omega)).trans ((f.same _ (by omega)).trans (keep _ (by omega) r))
  have frame : Frame N M J J x y := ⟨fun k l r _=>eq k (by omega) r,
    v.field.trans (f.field.trans (d.patch.mem.trans g.field)),
    v.val.trans (f.val.trans (d.patch.value.trans g.val)),
    v.res.trans (f.res.trans (d.patch.result.trans g.res))⟩
  refine ⟨y,(((load.seq copy).seq scan).seq endRun).mono ?_,frame,
    h.move frame (Nat.le_refl _) ((eq _ (by decide) (by omega)).trans h.cursor)
      ((v.same _ (by decide)).trans m),i',j'⟩
  obtain ⟨iw,jw⟩ := h.bounded _ sel.mem
  change i<N at iw
  change j<N at jw
  omega

#print axioms inspectRun
end Seed
end PortTwin
