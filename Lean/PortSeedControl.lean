import PortSeedStream
import PortChartGaugeControl
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Read the immutable control bank after the old-matching peel.
Neither the old pair pointer nor deck boundaries need be supplied
in volatile registers by a caller. -/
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

structure Control (x : Ctrl F P) (Z J E M P₀ : Nat) : Prop where
  start : x.index Z=J
  stop : x.index (Z+1)=E
  scratch : x.index (Z+3)=M
  queue : x.index (Z+12)=P₀

theorem Control.keep (c : Control x Z J E M P₀)
    (g : ∀k,Z≤k → k≤Z+12 → y.index k=x.index k) : Control y Z J E M P₀ :=
  ⟨(g _ (by omega) (by omega)).trans c.start,(g _ (by omega) (by omega)).trans c.stop,
    (g _ (by omega) (by omega)).trans c.scratch,(g _ (by omega) (by omega)).trans c.queue⟩

theorem Control.item {a b c d e f g h : Nat}
    (v : PortGauge.Reroll.Item x Z J E a M b c d e f g h T P₀) : Control x Z J E M P₀ :=
  ⟨v.start,v.stop,v.mask,v.queue⟩

structure Loaded (x : Ctrl F P) (K b d J E M P₀ : Nat) : Prop where
  key : x.index 40=K
  first : x.index 12=b
  last : x.index 15=d
  scratch : x.index 27=M
  start : x.index 47=J
  stop : x.index 48=E
  initial : x.index 45=P₀
  write : x.index 46=P₀

def setup : List Atom := [.mov 12 41,.mov 15 42,.get 47 35,.inc 35,.get 48 35,
  .inc 35,.inc 35,.get 27 35]
def move := (block setup ;;ₚ PortChart.Replay.many 35 9) ;;ₚ block [.get 45 35,.mov 46 45]
def leading (t : Table) := (steer t ;;ₚ PortGauge.Reroll.seek t) ;;ₚ move
def leadFee (N : Nat) := 62*N+29
def publish : List Atom := [.save 40 47,.inc 40,.save 40 48]
def prep (t : Table) := leading t ;;ₚ block publish

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem moveRun (sc : Scalars P) (lo : 49≤Z) (q : x.index 35=Z)
    (a : Anchor t u x b d) (c : Control x Z J E M P₀) :
    ∃ y, Runs sc u move x y 19 ∧ Untouched x y 11 48 ∧
      Loaded y (key t u.n) b d J E M P₀ := by
  let v := after sc x setup
  have f : Untouched x v 11 48 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k e
    simp only [v,after,setup,act];repeat rw [set_ne _ _ (by omega)]
  have stored : v.index 27=M ∧ v.index 47=J ∧ v.index 48=E ∧ v.index 35=Z+3 := by
    simp [v,after,setup,act,setI,put,q,c.start,c.stop,c.scratch,
      show Z≠12 by omega,show Z≠15 by omega,show Z+1≠12 by omega,show Z+1≠15 by omega,
      show Z+1≠47 by omega,show Z+1≠35 by omega,show Z+3≠12 by omega,show Z+3≠15 by omega,
      show Z+3≠35 by omega,show Z+3≠47 by omega,show Z+3≠48 by omega]
  let z := setI v 35 (v.index 35+9)
  have loc : z.index 35=Z+12 := by rw [show z.index 35=v.index 35+9 from rfl,stored.2.2.2]
  have get : z.index (z.index 35)=P₀ := by
    rw [loc,set_ne _ _ (by omega),f.same _ (by omega),c.queue]
  let y := after sc z [.get 45 35,.mov 46 45]
  refine ⟨y,((straight sc u x setup).seq (PortChart.Replay.manyRun sc u v 35 9)).seq
    (straight sc u z [.get 45 35,.mov 46 45]),⟨?_,rfl,rfl,rfl⟩,
    a.index,a.cursor,a.stop,stored.1,stored.2.1,stored.2.2.1,get,get⟩
  intro k e
  simp only [y,z,after,act];repeat rw [set_ne _ _ (by omega)]
  exact f.same _ e

theorem leadingRun (sc : Scalars P) (a : Saved t u x b d)
    (dim : x.index 1=physical u.n) (c : Control x (control t u.n) J E M P₀) :
    ∃ y, Runs sc u (leading t) x y (leadFee (physical u.n)) ∧ Untouched x y 11 48 ∧
      Loaded y (key t u.n) b d J E M P₀ := by
  obtain ⟨v,e,f,h⟩ := PortGauge.Deck.steerRun sc a dim
  obtain ⟨z,r,g,k,_⟩ := PortGauge.Reroll.seekRun sc t u ((f.same _ (by decide)).trans dim)
  have hi := PortGauge.Reroll.controlFloor t u.n
  have anchor : Anchor t u z b d := ⟨(g.same _ (by decide)).trans h.index,
    (g.same _ (by decide)).trans h.cursor,(g.same _ (by decide)).trans h.stop⟩
  have w : Untouched x z 11 48 := ⟨fun _ l=>(g.same _ (by omega)).trans (f.same _ (by omega)),
    g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩
  obtain ⟨y,o,t',out⟩ := moveRun sc hi k anchor (c.keep (fun _ l _=>w.same _ (by omega)))
  exact ⟨y,((e.seq r).seq o).mono (by unfold leadFee steerFee PortGauge.Reroll.seekFee;omega),
    trans w t',out⟩

#print axioms moveRun
#print axioms leadingRun
end Seed
end PortTwin
