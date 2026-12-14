import PortChartGaugeDeal

/-! The single emitted body handles every touched gate, including an empty suffix and repeated store resets. Its total rank count is the number of cards, not the number of probes. -/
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

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

omit [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem onward (h : Harvest F P)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks)) :
    Reached (reserve h.board) (selector h) (rack h.board)
      (visit (reserve h.board) (selector h) g k) ks := by
  obtain ⟨pre,eq,rfl⟩ := reach
  refine ⟨pre++[k],by rw [eq,List.append_assoc];rfl,?_⟩
  rw [traverse,traverse,List.foldl_append]
  rfl

theorem play (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Sound sc u s w) (busy : h.Busy u) (new : ∀k∈ks,k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g ks)
    (st : Scene a.tab u g (reserve h.board) M A₀ x₀ s₀ J ks)
    (anchor : Anchor a.tab u x₀ J (J+7*ks.length)) :
    ∃ y s₁ j, Runs sc u (whileCmd a) x₀ y (charge a u.n c₀ deg ks.length j+1) ∧
      Guard a.tab u M A₀ x₀ y ∧
      Scene a.tab u (traverse (reserve h.board) (selector h) g ks) (reserve h.board)
        M A₀ y s₁ (J+7*ks.length) [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+ks.length := by
  induction ks generalizing J g x₀ s₀ with
  | nil =>
    have stop : PortChart.test x₀ (.le 42 41) := by rw [PortChart.test,anchor.stop,anchor.cursor];simp
    exact ⟨x₀,s₀,0,(Runs.stop sc u stop (body a)).mono (by omega),Guard.refl _,st,by simp⟩
  | cons k ks ih =>
    have start : ¬PortChart.test x₀ (.le 42 41) := by rw [PortChart.test,anchor.stop,anchor.cursor,List.length_cons];omega
    obtain ⟨m,b,j,d,first,bound,pass,next,atTop,cost⟩ :=
      deal a hc deg ok busy (new _ List.mem_cons_self) reach st anchor
    obtain ⟨y,e,r,run,w,scene,pay⟩ :=
      ih (fun _ u=>new _ (List.mem_cons_of_mem _ u)) (onward h reach) next atTop
    have seq := Runs.again start first run
    refine ⟨y,e,j+r,seq.mono ?_,pass.trans w,?_,?_⟩
    · rw [List.length_cons,tally];omega
    · rw [List.length_cons,show J+7*(ks.length+1)=J+7+7*ks.length by omega]
      exact scene
    rw [Nat.add_mul,List.length_cons];omega

#print axioms play
end Device
end Gauge
end Reopen
end Exit
end PortChart

