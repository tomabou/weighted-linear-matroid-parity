import PortChartGaugeTrimClose
/-! Replay the same commands while retaining the settled lower-score
equations. The contact transfer changes only the matrix on the field
tape; it never invalidates the computed cache of depth minus price. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun PortGauge PortChart.Exit PortChart.Exit.Reopen.Gauge
def Layer {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] (N S D : Nat) (h : Harvest F P) (x : Ctrl F P) : Prop :=
  ∀i<N,Deck.value x (Cache.lower S i) = Spine.depths (reserve h.board) i - Cache.raw x D i
end PortShadow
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

open PortGauge.Deck (Geometry)
variable {D S : Nat} {t₀ : TensorBlocks.Table}

open PortGauge.Form (Ranges Compiled)
variable {T C L X : Nat}


variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
variable {R : Nat}

theorem runContactScored (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (p : Staged a.tab u h M A₀ S D x₀ s₀ J) :
    ∃ y s₁ j, Runs sc u (drive a) x₀ y (fee a u.n c₀ deg h.board.new.length j) ∧
      (∃ m,PortGauge.Cache.Frame x₀ m S (PortBill.physical u.n) ∧ Guard a.tab u M A₀ m y) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board)
        M A₀ y s₁ (start h J+7*h.board.new.length) [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+h.board.new.length ∧
      2*h.board.new.length≤PortBill.physical u.n ∧
      PortShadow.Layer (PortBill.physical u.n) S D h y := by
  have order : (orders h).Perm (reserve h.board).cs := (List.reverse_perm _).symm
  have new : h.board.new⊆(reserve h.board).cs :=
    fun _ m=>order.subset (List.mem_append_right _ m)
  have limit := count p ok.vault
  have hn := Nat.lt_of_lt_of_le p.chart.live.live.positive p.chart.live.live.narrow
  obtain ⟨m,z,f,b⟩ := PortGauge.Cache.run sc u p.args p.ledger order
  have scene := p.chart.activate ok.vault new f b
  obtain ⟨y,s₁,j,q,hold,paid,guard⟩ := executeContact a hc deg ok busy routes scene
  refine ⟨y,s₁,j,(z.seq q).mono (billed a _ _ _ _ _ hn (by omega)),⟨m,f,hold⟩,paid,guard,?_,?_⟩
  · rw [orders,List.length_append] at limit
    omega
  intro i il
  have eq : PortGauge.Cache.raw y D i=PortGauge.Cache.raw x₀ D i := by
    have := p.args.safe
    rw [PortGauge.Cache.raw,PortGauge.Cache.raw,PortGauge.Deck.value,
      PortGauge.Deck.value,hold.value,f.outside _ (by omega),f.outside _ (by omega)]
  rw [eq,PortGauge.Deck.value,hold.value]
  exact b.score i il

theorem runRawPinsScored (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (p : RawBoard a.tab u h M A₀ S D T C L J E X x₀ s₀)
    (pins : PortGauge.Trim.ptrs x₀ (PortBill.physical u.n) J R (orders h)) :
    ∃ y s₁ j,Runs sc u (fromRaw a) x₀ y (allFee a u.n c₀ deg h.board.new.length j) ∧
      (∃ v m,Compiled a.tab u x₀ v T L (start h J) E ∧
        PortGauge.Form.Booklet v (PortBill.physical u.n) S E A₀ (reserve h.board) J (orders h) ∧
        PortGauge.Trim.ptrs v (PortBill.physical u.n) J R (orders h) ∧
        PortGauge.Cache.Frame v m S (PortBill.physical u.n) ∧ Guard a.tab u M A₀ m y) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) M A₀ y s₁ E [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+h.board.new.length ∧
      2*(orders h).length≤PortBill.physical u.n ∧
      PortShadow.Layer (PortBill.physical u.n) S D h y := by
  obtain ⟨v,z,f,stage,book,pins'⟩ := p.compilePins ok pins
  obtain ⟨y,b,j,q,⟨m,u₁,w₁⟩,st,guard,_,layer⟩ := runContactScored a hc deg ok busy routes stage
  rw [p.input.last] at st
  refine ⟨y,b,j,(z.seq q).mono ?_,⟨v,m,f,book,pins',u₁,w₁⟩,st,guard,count stage ok.vault,layer⟩
  unfold allFee fee
  simp only [Nat.mul_assoc];omega
#print axioms runContactScored
#print axioms runRawPinsScored

end Device
end Gauge
end Reopen
end Exit
end PortChart
