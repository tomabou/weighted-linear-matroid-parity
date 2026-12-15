import PortChartGaugeDisplay

/-! A single real post-pivot program from raw prices, physical memberships and axis addresses. There is no assumed first contact, precomputed depth or reset count. The charged prefix has a separate quadratic scalar bound. -/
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

def drive (a : Recipe .rect (2*l) (4*l+1)) :=
  PortGauge.Cache.cmd ;;ₚ full a

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

def orders (h : Harvest F P) := h.board.old++h.board.new
def start (h : Harvest F P) (J : Nat) := J+7*h.board.old.length

structure Staged (t : TensorBlocks.Table) (u : Input F P) (h : Harvest F P)
    (M A S D : Nat) (x : Ctrl F P) (s : Store F) (J : Nat) : Prop where
  chart : Display t u (rack h.board) (reserve h.board) M A S D x s (start h J) h.board.new
  args : PortGauge.Cache.Inputs x (PortBill.physical u.n) S D J (orders h)
  ledger : PortGauge.Cache.Ledger x (PortBill.physical u.n) S (reserve h.board) J (orders h)

def fee (a : Recipe .rect (2*l) (4*l+1)) (n c deg len j : Nat) :=
  103*PortBill.physical n*PortBill.physical n+charge a n c deg len j

theorem billed (a : Recipe .rect (2*l) (4*l+1)) (n c deg len j : Nat)
    (hn : 0<PortBill.physical n) (bounded : i≤PortBill.physical n) :
    PortGauge.Cache.payment (PortBill.physical n) i + debit a n c deg len j ≤ fee a n c deg len j := by
  have e := PortGauge.Cache.linear hn bounded
  have z := Nat.le_mul_of_pos_right (PortBill.physical n) hn
  unfold debit fee PortGauge.Deck.steerFee
  rw [Nat.mul_assoc] at e
  rw [Nat.mul_assoc]
  omega

omit [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem count (p : Staged t₀ u h M A₀ S D x₀ s₀ J)
    (v : Vault sc u (rack h.board) (reserve h.board)) :
    2*(orders h).length≤PortBill.physical u.n := by
  have sub : (rack h.board).axes⊆List.range (PortBill.physical u.n) :=
    fun _ a=>List.mem_range.mpr (p.chart.size _ a)
  have wide : (rack h.board).axes.length≤PortBill.physical u.n := by
    by_cases yes : (rack h.board).axes.length≤PortBill.physical u.n
    · exact yes
    have eq := (ParityAcyclic.full v.grounded.sparse.1 sub (by rw [List.length_range];omega)).length_eq
    rw [List.length_range] at eq
    omega
  have z := Nat.le_trans (Gauge.size v) wide
  change 2*(orders h).reverse.length≤_ at z
  rw [List.length_reverse] at z
  exact z


theorem run (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Sound sc u s w) (busy : h.Busy u) (routes : Nat→List Nat)
    (p : Staged a.tab u h M A₀ S D x₀ s₀ J) :
    ∃ y s₁ j, Runs sc u (drive a) x₀ y (fee a u.n c₀ deg h.board.new.length j) ∧
      (∃ m,PortGauge.Cache.Frame x₀ m S (PortBill.physical u.n) ∧ Guard a.tab u M A₀ m y) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board)
        M A₀ y s₁ (start h J+7*h.board.new.length) [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+h.board.new.length ∧
      2*h.board.new.length≤PortBill.physical u.n := by
  have order : (orders h).Perm (reserve h.board).cs := (List.reverse_perm _).symm
  have new : h.board.new⊆(reserve h.board).cs :=
    fun _ m=>order.subset (List.mem_append_right _ m)
  have limit := count p ok.vault
  have hn := Nat.lt_of_lt_of_le p.chart.live.live.positive p.chart.live.live.narrow
  obtain ⟨m,z,f,b⟩ := PortGauge.Cache.run sc u p.args p.ledger order
  have scene := p.chart.activate ok.vault new f b
  obtain ⟨y,s₁,j,q,hold,paid,guard⟩ := execute a hc deg ok busy routes scene
  refine ⟨y,s₁,j,(z.seq q).mono (billed a _ _ _ _ _ hn (by omega)),⟨m,f,hold⟩,paid,guard,?_⟩
  rw [orders,List.length_append] at limit
  omega

#print axioms run
end Device
end Gauge
end Reopen
end Exit
end PortChart

