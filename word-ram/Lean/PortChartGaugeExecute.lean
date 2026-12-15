import PortChartGaugeCycle

/-! Full charged, deterministic execution of every post-augmentation gauge from a stored geometric chart. Old gates require no card; the output is exactly the chart consumed by re-entry, not an existentially equivalent normalization. -/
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

theorem initial (ok : h.Sound sc u s w) :
    Reached (reserve h.board) (selector h) (rack h.board) (rack h.board) h.board.new := by
  refine ⟨h.board.old,?_,?_⟩
  · exact List.reverse_reverse _
  exact (Heritage.skips _ _ (fun _ m=>Heritage.notNew ok m)).symm

theorem endChart (ok : h.Sound sc u s w) (routes : Nat→List Nat) :
    Heritage.post h routes=traverse (reserve h.board) (selector h) (rack h.board) h.board.new := by
  rw [Heritage.postEq,sweep]
  have eq : (reserve h.board).cs.reverse=h.board.old++h.board.new := List.reverse_reverse _
  have off : traverse (reserve h.board) (selector h) (rack h.board) h.board.old=rack h.board :=
    Heritage.skips _ _ (fun _ m=>Heritage.notNew ok m)
  rw [eq,traverse,List.foldl_append]
  unfold traverse at off
  rw [off]
  rfl

def debit (a : Recipe .rect (2*l) (4*l+1)) (n c deg len j : Nat) :=
  steerFee (PortBill.physical n) + (charge a n c deg len j+1)

theorem execute (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Sound sc u s w) (busy : h.Busy u) (routes : Nat→List Nat)
    (st : Scene a.tab u (rack h.board) (reserve h.board) M A₀ x₀ s₀ J h.board.new) :
    ∃ y s₁ j, Runs sc u (full a) x₀ y (debit a u.n c₀ deg h.board.new.length j) ∧
      Guard a.tab u M A₀ x₀ y ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board)
        M A₀ y s₁ (J+7*h.board.new.length) [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+h.board.new.length := by
  obtain ⟨m,p,a₀,b⟩ := PortGauge.Deck.steerRun sc st.saved st.live.live.factors.dim
  obtain ⟨f,q⟩ := st.refresh a₀
  obtain ⟨y,s₁,j,walk,guard,scene,budget⟩ :=
    play a hc deg ok busy (fun _ m=>m) (initial ok) q b
  rw [endChart ok routes]
  exact ⟨y,s₁,j,p.seq walk,f.trans guard,scene,budget⟩

#print axioms execute
end Device
end Gauge
end Reopen
end Exit
end PortChart

