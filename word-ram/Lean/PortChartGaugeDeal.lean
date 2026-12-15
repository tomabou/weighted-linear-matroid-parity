import PortChartGaugeAction

/-! A single compiled card step returns to the loop head even after a genuine rebuild. It advances exactly one logical visit and leaves the same static deck available for every remaining visit. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Device
open StencilClipSpec (agrees)
open FiveStore (eval dense Store)
open PortBill (physical)
open FiveBound (width)
variable {A : Nat→Nat→F} {s₀ s₁ : Store F}

open RollKernel (Recipe)
open FiveStoreBudget (credit tick)
open PortClip (Live Returned)
open PortGauge.Seek (Ready)
variable {l n j c₀ : Nat} {x₀ : Ctrl F P}

open PortGauge.Deck (Gap Card Anchor Saved Guard Still key prepare steer prepFee steerFee)
open Heritage (selector)
variable {h : Harvest F P} {todo ks : List Nat} {y₀ z₀ : Ctrl F P}
    {M A₀ J E : Nat} {g₁ g₂ : Tray F}

variable {t₀ : TensorBlocks.Table} {z : Ctrl F P}

omit [DecidableEq F] [LE P] [DecidableLE P] in
theorem Scene.refresh (a : Scene t₀ u g w M A₀ x₀ s₀ J ks)
    (h : Replay.Untouched x₀ y₀ 11 44) :
    Guard t₀ u M A₀ x₀ y₀ ∧ Scene t₀ u g w M A₀ y₀ s₀ J ks := by
  have e : PortGauge.Deck.Changes t₀ u M x₀ y₀ := PortGauge.Deck.spare h
  have guard := e.guard a.gap
  have lay : Layout g g := ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨guard,guard.gap a.gap,e.buffer a.gap a.live,a.size,a.matrix,
    a.cards.move lay (guard.still a.gap),a.saved.move a.gap guard (PortGauge.Deck.sameKey h)⟩

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem deal (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Sound sc u s w) (busy : h.Busy u) (new : k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks))
    (st : Scene a.tab u g (reserve h.board) M A₀ x₀ s₀ J (k::ks))
    (anchor : Anchor a.tab u x₀ J (J+7*(k::ks).length)) :
    let g' := visit (reserve h.board) (selector h) g k
    ∃ y s₁ j steps, Runs sc u (body a) x₀ y steps ∧ steps+2≤charge a u.n c₀ deg 1 j ∧
      Guard a.tab u M A₀ x₀ y ∧ Scene a.tab u g' (reserve h.board) M A₀ y s₁ (J+7) ks ∧
      Anchor a.tab u y (J+7) (J+7+7*ks.length) ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+1 := by
  have hn : 0<u.n := by
    have nz := Nat.lt_of_lt_of_le st.live.live.positive st.live.live.narrow
    unfold PortBill.physical at nz;omega
  have f := st.gap
  obtain ⟨m,p,ch,pointer,req⟩ := PortGauge.Deck.prepareRun sc f st.live anchor st.cards.1
  have g₀ := ch.guard f
  have lo := f.lo
  have room := f.hi
  have saved : Saved a.tab u m (J+7) (J+7+7*ks.length) := by
    refine ⟨pointer,?_⟩
    rw [g₀.keep _ (Nat.le_refl _) (by omega) (.inl (by omega)),st.saved.stop,List.length_cons];omega
  obtain ⟨v,b,j,r,act,d,_,_,eq⟩ := actual a (Nat.le_refl _) deg ok busy new reach
    (ch.buffer f st.live) st.size st.matrix req
  obtain ⟨g₁,fixed⟩ := PortGauge.Deck.returned d.returned (g₀.gap f)
  have g₂ := g₀.trans g₁
  have layout : Layout g (clear g (reserve h.board) k r) := runLayout g (reserve h.board) k r (support (reserve h.board) k g.axes)
  have before : Scene a.tab u (clear g (reserve h.board) k r) (reserve h.board) M A₀ v b (J+7) ks :=
    ⟨g₂.gap f,d.returned.buffer,by rw [layout.axes];exact st.size,d.matrix,
      st.cards.2.move layout (g₂.still f),saved.move (g₀.gap f) g₁ fixed⟩
  obtain ⟨y,z,w₀,nextAnchor⟩ := PortGauge.Deck.steerRun sc before.saved
    before.live.live.factors.dim
  obtain ⟨g₃,after⟩ := before.refresh w₀
  dsimp only
  rw [eq]
  exact ⟨y,b,j,_,(p.seq act).seq z,next a hn hc deg _,g₂.trans g₃,after,nextAnchor,d.budget⟩

#print axioms deal
end Device
end Gauge
end Reopen
end Exit
end PortChart

