import PortMaskFaces
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Recover all three orientation words on an actual labelled cut.
Both the old and replacement path are executable at a fixed code address. -/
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

structure Oriented (p : Gate Nat) (x : Ctrl F P) : Prop where
  top : x.index 18=tip p
  base : x.index 19=bud p
  rev : x.index 20=(!p.tipRow).toNat

def choose (freshen : Bool) := ((resolve freshen ;;ₚ face) ;;ₚ orientLabels) ;;ₚ orientMode freshen

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem chooseRun (sc : Scalars P) (u : Input F P)
    (a : House N M T U n w X Y x) (q : Head N M T U n J E E₀ x)
    (lo : T+2*N≤J) (high : J+7≤D) (key : x.index J=k) (dst : x.index (J+3)=D)
    (data : ∀j<N,x.index (D+j)=(w.zones n k j).toNat)
    (rows : x.index 24=(X.filter (w.zones n k)).length)
    (cols : x.index 25=(Y.filter (w.zones n k)).length) (valid : k+n<N/2)
    (h : Models w n X Y freshen k p) :
    ∃y,Runs sc u (choose freshen) x y (9*N+25) ∧ At x y ∧
      Head N M T U n J E E₀ y ∧ Oriented p y := by
  have floor:=a.map.lo
  obtain ⟨v,b,f,r,c⟩:=resolveRun sc u a.raw q key valid freshen
  have input : ∀j<N,v.index (D+j)=(w.zones n k j).toNat :=
    fun _ l=>(f.same _ (by omega)).trans (data _ l)
  obtain ⟨z,d,g,kp,bit,zero⟩:=faceRun sc u ((f.same _ (by decide)).trans q.cursor)
    (by omega) ((f.same _ (by omega)).trans dst) input (by omega) r (pointBound a.raw valid freshen).1
  obtain ⟨b₁,r₁,f₁,c₁⟩:=labelsRun (p₀:=points w n freshen k) sc u
    ((kp 13 (by decide) (by decide) (by decide) (by decide)).trans r)
    ((kp 14 (by decide) (by decide) (by decide) (by decide)).trans c) bit zero
  have fixed (j : Nat) (r : j<11 ∨ 21≤j ∧ j≠37) : b₁.index j=x.index j :=
    (f₁.same _ (by omega)).trans ((kp _ (by omega) (by omega) (by omega) (by omega)).trans
      (f.same _ (by omega)))
  obtain ⟨y,r₂,f₂,c₂⟩:=modeRun sc u c₁ ((fixed _ (by decide)).trans rows)
    ((fixed _ (by decide)).trans cols) freshen
  have keep (j : Nat) (e : j<11 ∨ 21≤j ∧ j≠37) : y.index j=x.index j :=
    (f₂.same _ (by omega)).trans (fixed _ e)
  exact ⟨y,(((b.seq d).seq r₁).seq r₂).mono (by omega),
    ⟨fun _ l=>keep _ (by omega),f₂.field.trans (f₁.field.trans (g.field.trans f.field)),
      f₂.val.trans (f₁.val.trans (g.val.trans f.val)),f₂.res.trans (f₁.res.trans (g.res.trans f.res))⟩,
    q.keep (fun _ l=>keep _ (by omega)),
    (f₂.same _ (by decide)).trans (c₁.tip.trans h.left.symm),
    (f₂.same _ (by decide)).trans (c₁.bud.trans h.right.symm),
    by rw [h.mode];exact c₂⟩

#print axioms chooseRun
end Masks
end PortTwin
