import PortSeedLink
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Return a one-past-the-end pointer to the restored labels. The
extra control field is also filled by the machine, not a premise. -/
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

open PortGauge.Reroll (control)
variable {Z T U W : Nat}

structure Note (Z : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀k,k≠11 → k≠35 → k≠Z+13 → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Note.state (f : Note Z x y) (h : State N M P₀ J E x xs) (hi : M+N≤Z) :
    State N M P₀ J E y xs := by
  have lo := h.floor
  have e := h.rest
  exact ⟨lo,e,h.high,(f.keep _ (by decide) (by decide) (by omega)).trans h.first,
    (f.keep _ (by decide) (by decide) (by omega)).trans h.last,
    (f.keep _ (by decide) (by decide) (by omega)).trans h.scratch,
    (f.keep _ (by decide) (by decide) (by omega)).trans h.cursor,
    (f.keep _ (by decide) (by decide) (by omega)).trans h.stop,
    (f.keep _ (by decide) (by decide) (by omega)).trans h.dim,
    h.data.keep (fun k a b=>f.keep k (by omega) (by omega) (by omega)),h.bounded⟩

def report (t : Table) := (PortGauge.Reroll.seek t ;;ₚ PortChart.Replay.many 35 13) ;;ₚ block [.save 35 46]
def read (t : Table) := (prep t ;;ₚ stream) ;;ₚ report t
def readFee (N L : Nat) := 109*N+49+streamFee N L

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem reportRun (sc : Scalars P) (t : Table) (u : Input F P)
    (dim : x.index 1=physical u.n) :
    ∃ y, Runs sc u (report t) x y (47*physical u.n+17) ∧
      Note (control t u.n) x y ∧ y.index (control t u.n+13)=x.index 46 := by
  obtain ⟨z,e,f,k,g⟩ := PortGauge.Reroll.seekRun sc t u dim
  let v := setI z 35 (z.index 35+13)
  have pos : v.index 35=control t u.n+13 := by rw [set_eq,k]
  have last : v.index 46=x.index 46 := g _ (by decide) (by decide)
  let y := after sc v [.save 35 46]
  refine ⟨y,((e.seq (PortChart.Replay.manyRun sc u z 35 13)).seq
    (straight sc u v [.save 35 46])).mono ?_,⟨?_,f.field,f.val,f.res⟩,?_⟩
  · change PortGauge.Reroll.seekFee _+13+1≤_
    unfold PortGauge.Reroll.seekFee;omega
  · intro i a b c
    simp only [y,after,act,pos]
    rw [set_ne _ _ c,set_ne _ _ b,g _ a b]
  · simp only [y,after,act,pos,set_eq,last]

theorem readRun (sc : Scalars P) (a : Saved t u x (P₀+3*xs.length) (P₀+5*xs.length))
    (dim : x.index 1=physical u.n) (c : Control x (control t u.n) J E M P₀)
    (bot : key t u.n+2≤P₀) (room : P₀+2*xs.length≤M) (hi : M+physical u.n≤control t u.n)
    (apart : control t u.n+14≤J)
    (data : words (tape x) (P₀+3*xs.length) xs)
    (bounded : ∀e∈xs,e.1<physical u.n ∧ e.2<physical u.n) :
    ∃ y, Runs sc u (read t) x y (readFee (physical u.n) xs.length) ∧
      Lane (key t u.n) P₀ (control t u.n+14) x y ∧ Saved t u y J E ∧
      State (physical u.n) M P₀ J E y xs ∧ y.index (control t u.n+13)=P₀+2*xs.length ∧
      ∀k, M≤k → k<control t u.n+13 → y.index k=x.index k := by
  obtain ⟨z,e,f,h,d⟩ := lanesRun sc a dim c bot room (by omega) data bounded
  obtain ⟨y,r,w,last⟩ := reportRun sc t u d.dim
  have lo := PortGauge.Deck.floor t u.n
  exact ⟨y,(e.seq r).mono (by unfold readFee;omega),
    ⟨fun k a b g=>(w.keep _ (by omega) (by omega) (by omega)).trans (f.keep k a b (by omega)),
      w.field.trans f.field,w.val.trans f.val,w.res.trans f.res⟩,
    ⟨(w.keep _ (by omega) (by omega) (by omega)).trans h.cursor,
      (w.keep _ (by omega) (by omega) (by omega)).trans h.stop⟩,
    w.state d hi,last.trans d.last,fun k a b=>(w.keep _ (by omega) (by omega) (by omega)).trans
      (f.keep k (by omega) (by omega) (by omega))⟩

#print axioms readRun
end Seed
end PortTwin
