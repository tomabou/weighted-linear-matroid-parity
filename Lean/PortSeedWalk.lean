import PortSeedStamp
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One single body for filling every crossing card, irrespective
of mask nesting and of the ordering chosen by either peel. -/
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


theorem Frame.all (f : Frame N M b E x y) (safe : 49≤M) (h : M+N≤J) :
    ∀k,J≤k → k<b ∨ E≤k → y.index k=x.index k :=
  fun k a c=>f.keep k (by omega) (by omega) c

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem walkRun (sc : Scalars P) (u : Input F P) (h : State N M P₀ J E x xs)
    (c : blanks N M A E x J ps) (cho : Chosen a m ps xs) (short : xs.length≤N)
    (len : E=J+7*ps.length) :
    ∃ y, Runs sc u walk x y (cost N ps.length) ∧ Frame N M J E x y ∧
      State N M P₀ E E y xs ∧ cards N M A y a m J ps := by
  induction ps generalizing J x with
  | nil =>
    simp at len
    subst E
    have stop : test x (.le 48 47) := by rw [test,h.cursor,h.stop];omega
    exact ⟨x,(Runs.stop sc u stop step).mono (by simp [cost]),Frame.refl _,h,trivial⟩
  | cons p ps ih =>
    rw [List.length_cons] at len
    have low := h.floor
    have mid := h.rest
    have high := h.high
    have go : ¬test x (.le 48 47) := by rw [test,h.cursor,h.stop];omega
    have sel := cho p List.mem_cons_self
    obtain ⟨z,e,f,v,b,t⟩ := stepRun sc u h c.1 sel short
    obtain ⟨y,o,a',last,d⟩ := ih v (c.2.keep (fun k l=>f.keep k (by omega)
      (by omega) (by omega))) (fun q m=>cho q (List.mem_cons_of_mem _ m)) (by omega)
    have keep := a'.all (by omega) high
    have r : Bare N M A E y p J := b.keep (fun k l j=>keep k l (by omega))
    refine ⟨y,(Runs.again go e o).mono ?_,f.trans a' (by omega) (by omega),last,
      r.fill sel h.bounded ((keep _ (by omega) (by omega)).trans t.origin)
        ((keep _ (by omega) (by omega)).trans t.image)
        ((keep _ (by omega) (by omega)).trans t.scratch),d⟩
    unfold cost
    rw [List.length_cons,Nat.succ_mul ps.length]
    omega

theorem Frame.input (f : Frame (physical u.n) M J (J+7*ps.length) x y)
    (g : Gap t u M A x) (liv : Live t u s x) (saved : Saved t u x J (J+7*ps.length))
    (lo : M+physical u.n≤J) (hi : J+7*ps.length≤A)
    (ready : cards (physical u.n) M A y a m J ps)
    (free : Vacant (eval s) ps) :
    InputState t u s M A J y a m ps := by
  have h := StencilPivotWindow.ceiling t
  have bot := PortGauge.Deck.floor t u.n
  have w := PortGauge.Deck.span t u.n
  have left := g.lo
  have top := g.top
  have eq : y.index (header t+1)=x.index (header t+1) :=
    f.keep _ (by omega) (by omega) (by omega)
  refine ⟨⟨g.lo,g.hi,by rw [eq];exact top⟩,StencilPivotWindow.keep liv ?_ (fun i _=>congrFun f.field i),
    ⟨(f.keep _ (by omega) (by omega) (by omega)).trans saved.cursor,
    (f.keep _ (by omega) (by omega) (by omega)).trans saved.stop⟩,ready,free⟩
  intro i e
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at e
  exact f.keep _ (by omega) (by omega) (by omega)

#print axioms walkRun
#print axioms Frame.input
end Seed
end PortTwin
