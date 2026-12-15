import PortChartGaugeTariff
import PortChartGaugeReentry

/-! An actual touched key does not supply its pivot. The same executable segment locates the first admissible donor, computes the guarded reciprocal, forms both factors, dispatches the update, and performs any required rebuild. -/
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

open Heritage (selector)
variable {h : Harvest F P} {todo ks : List Nat} {y₀ : Ctrl F P}

def program (a : Recipe .rect (2*l) (4*l+1)) :=
  PortGauge.Seek.cmd a.tab ;;ₚ PortGauge.cmd a

structure Updated (t : TensorBlocks.Table) (u : Input F P) (g : Tray F) (w : Books P)
    (k r : Nat) (s₀ s₁ : Store F) (x y : Ctrl F P) (j : Nat) : Prop where
  returned : Returned t u s₁ x y
  event : tick (width u.n) s₀ (packet (eval s₀) w k r)=some (s₁,j)
  matrix : agrees (clear g w k r).M (eval s₁) (clear g w k r).rows (clear g w k r).cols
  budget : j*width u.n+FiveStore.width s₁ ≤ FiveStore.width s₀+1
  narrow : FiveStore.width s₁<width u.n

variable [DecidableEq P] [Std.IsLinearOrder P]

theorem invoked (a : Recipe .rect (2*l) (4*l+1)) (hc : required a≤c₀) (deg : Nat)
    (v : Vault sc u g w) (p : Pivot g w k r) (need : k∈todo)
    (choice : Spine.first w todo g k=some r)
    (live : Live a.tab u s₀ x₀) (size : ∀i∈g.axes,i<PortBill.physical u.n)
    (pre : agrees g.M (eval s₀) g.rows g.cols)
    (inp : Ready u (query w k) x₀ (opposite g w k)) :
    ∃ y s₁ j, Runs sc u (program a) x₀ y (tariff a u.n c₀ deg j) ∧
      Updated a.tab u g w k r s₀ s₁ x₀ y j := by
  have located := (found v p.key pre need).trans choice
  have le := slotsBound (k:=k) v size
  obtain ⟨m,seek,window,loaded⟩ := PortGauge.Seek.run sc live inp
    (fun _ a=>size _ (oppositeAxis a)) (size _ (v.scope _ p.key _ (exclusive v p.key).2)) located
  rw [arrangement.1,arrangement.2] at loaded
  have state := window.returned live
  obtain ⟨hd,hr,nz⟩ := slots v p
  have d := size _ (List.mem_append_left _ hd)
  have gate := size _ (List.mem_append_right _ hr)
  have hn : 0<u.n := by unfold PortBill.physical at d;omega
  have valid : PortGauge.Valid u.n s₀ (first w k r) (second w k r) :=
    ⟨d,gate,by rw [←pre _ hd _ hr];exact nz⟩
  obtain ⟨y,s₁,j,act,event,out⟩ := PortGauge.run a sc state.buffer loaded valid
  have spec := FiveStoreBudget.tick_spec event
  refine ⟨y,s₁,j,(seek.seq act).mono (Nat.le_trans (Nat.le_succ _) (fullFee a hn le hc deg j)),
    ⟨⟨out.buffer,state.frame.trans out.frame,out.value.trans state.value,out.result.trans state.result⟩,
      event,after v p pre event,?_,spec.2.2 (FiveBound.width_pos hn)⟩⟩
  simpa only [PortGauge.edit,FiveStoreBudget.credit,FiveStoreBudget.force,Nat.zero_mul,Nat.add_zero] using spec.2.1

variable [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem actual (a : Recipe .rect (2*l) (4*l+1)) (hc : required a≤c₀) (deg : Nat)
    (ok : h.Sound sc u s w) (busy : h.Busy u) (new : k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g ks)
    (live : Live a.tab u s₀ x₀) (size : ∀i∈g.axes,i<PortBill.physical u.n)
    (pre : agrees g.M (eval s₀) g.rows g.cols)
    (inp : Ready u (query (reserve h.board) k) x₀ (opposite g (reserve h.board) k)) :
    let v := reserve h.board
    ∃ y s₁ j r, Runs sc u (program a) x₀ y (tariff a u.n c₀ deg j) ∧
      Updated a.tab u g v k r s₀ s₁ x₀ y j ∧ selector h g k=some r ∧
      Pivot g v k r ∧ visit v (selector h) g k=clear g v k r := by
  obtain ⟨r,choice,p,done⟩ := Heritage.touches ok busy new reach
  obtain ⟨before,_,rfl⟩ := reach
  have now := (tour ok.vault (selector h) before).vault
  obtain ⟨y,s₁,j,exec,out⟩ := invoked a hc deg now p new choice live size pre inp
  exact ⟨y,s₁,j,r,exec,out,choice,p,done⟩

#print axioms invoked
#print axioms actual
end Device
end Gauge
end Reopen
end Exit
end PortChart

