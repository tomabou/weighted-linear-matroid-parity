import PortMaskPin
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Pins survive the full, data-dependent gate producer, including
    labels that happen to share the same incidence bits. -/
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


open PortGauge.Trim (ptrs)
variable {ks : List Nat} {D : Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem walkPins (sc : Scalars P) (u : Input F P) (h : State N M P₀ J E x xs)
    (c : blanks N M A E x J ps) (cho : Chosen a m ps xs) (short : xs.length≤N)
    (len : E=J+7*ps.length) (count : ks.length=ps.length) (pins : ptrs x N J D ks) :
    ∃ y, Runs sc u walk x y (cost N ps.length) ∧ Frame N M J E x y ∧
      State N M P₀ E E y xs ∧ cards N M A y a m J ps ∧ ptrs y N J D ks := by
  induction ps generalizing J x D ks with
  | nil =>
    simp at len
    subst E
    have stop : test x (.le 48 47) := by rw [test,h.cursor,h.stop];omega
    exact ⟨x,(Runs.stop sc u stop step).mono (by simp [cost]),Frame.refl _,h,trivial,pins⟩
  | cons p ps ih =>
    rcases ks with _|⟨k,ks⟩
    · simp at count
    simp only [List.length_cons,Nat.succ.injEq] at count
    rw [List.length_cons] at len
    have low := h.floor
    have mid := h.rest
    have high := h.high
    have go : ¬test x (.le 48 47) := by rw [test,h.cursor,h.stop];omega
    have sel := cho p List.mem_cons_self
    obtain ⟨z,e,f,v,b,t,cell⟩ := stepWithPin sc u h c.1 sel short
    obtain ⟨y,o,a',last,d,tail⟩ := ih v (c.2.keep (fun k l=>f.keep k (by omega)
      (by omega) (by omega))) (fun q m=>cho q (List.mem_cons_of_mem _ m)) (by omega)
      count (PortGauge.Trim.ptrs.move pins.2 (fun i l _=>f.keep _ (by omega) (by omega) (by omega)))
    have keep := a'.all (by omega) high
    have r : Bare N M A E y p J := b.keep (fun k l j=>keep k l (by omega))
    refine ⟨y,(Runs.again go e o).mono ?_,f.trans a' (by omega) (by omega),last,
      ⟨r.fill sel h.bounded ((keep _ (by omega) (by omega)).trans t.origin)
        ((keep _ (by omega) (by omega)).trans t.image)
        ((keep _ (by omega) (by omega)).trans t.scratch),d⟩,(keep _ (by omega) (by omega)).trans (cell.trans pins.1),tail⟩
    unfold cost
    rw [List.length_cons,Nat.succ_mul ps.length]
    omega

#print axioms walkPins
end Seed
end PortTwin
