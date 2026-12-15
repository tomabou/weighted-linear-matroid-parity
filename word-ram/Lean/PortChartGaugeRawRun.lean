import PortChartGaugeContactDrive

/-! Actual signed-contact post-pivot gauge program from ordered axis labels and raw records. Includes address construction, mask readout, price aggregation, deterministic tip search, rank edit and reset costs. -/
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

def fromRaw (a : Recipe .rect (2*l) (4*l+1)) :=
  PortGauge.Form.cmd a.tab ;;ₚ drive a

def allFee (a : Recipe .rect (2*l) (4*l+1)) (n c deg len j : Nat) :=
  195*PortBill.physical n*PortBill.physical n+charge a n c deg len j

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

structure RawBoard (t : TensorBlocks.Table) (u : Input F P) (h : Harvest F P)
    (M A S D T C L J E X : Nat) (x : Ctrl F P) (s : Store F) : Prop where
  input : Ranges t u (rack h.board) (reserve h.board) h.board.old h.board.new
    x M A S D T C L J (start h J) E X
  live : Live t u s x
  size : ∀i∈(rack h.board).axes,i<PortBill.physical u.n
  matrix : agrees (rack h.board).M (eval s) (rack h.board).rows (rack h.board).cols
  signed : ∀i∈(rack h.board).axes,PortGauge.Cache.raw x D i=(reserve h.board).p i



theorem RawBoard.compile (p : RawBoard t₀ u h M A₀ S D T C L J E X x₀ s₀)
    (ok : h.Contact sc u) :
    ∃ m,Runs sc u (PortGauge.Form.cmd t₀) x₀ m (92*PortBill.physical u.n*PortBill.physical u.n) ∧
      Compiled t₀ u x₀ m T L (start h J) E ∧ Staged t₀ u h M A₀ S D m s₀ J := by
  have order : (orders h).Perm (reserve h.board).cs := (List.reverse_perm _).symm
  have fit (k : Nat) (mk : k∈h.board.new) : tip (reserve h.board) k<PortBill.physical u.n := by
    have m := order.subset (List.mem_append_right h.board.old mk)
    exact p.size _ (ok.vault.scope _ m _ (exclusive ok.vault m).2)
  obtain ⟨m,run,f,chart,args,ledger⟩ :=
    PortGauge.Form.assemble sc p.input p.live p.matrix p.size fit p.signed
  have stage : Staged t₀ u h M A₀ S D m s₀ J := ⟨chart,args,ledger⟩
  have sub : (rack h.board).axes⊆List.range (PortBill.physical u.n) :=
    fun _ a=>List.mem_range.mpr (p.size _ a)
  have wide : (rack h.board).axes.length≤PortBill.physical u.n := by
    by_cases yes : (rack h.board).axes.length≤PortBill.physical u.n
    · exact yes
    have eq := (ParityAcyclic.full ok.vault.grounded.sparse.1 sub (by rw [List.length_range];omega)).length_eq
    rw [List.length_range] at eq
    omega
  have hn := Nat.lt_of_lt_of_le p.live.live.positive p.live.live.narrow
  have c := count stage ok.vault
  rw [orders,List.length_append] at c
  exact ⟨m,run.mono (PortGauge.Form.quadratic hn wide (by omega)),f,stage⟩

theorem runRaw (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (p : RawBoard a.tab u h M A₀ S D T C L J E X x₀ s₀) :
    ∃ y s₁ j,Runs sc u (fromRaw a) x₀ y (allFee a u.n c₀ deg h.board.new.length j) ∧
      (∃ v m,Compiled a.tab u x₀ v T L (start h J) E ∧
        PortGauge.Cache.Frame v m S (PortBill.physical u.n) ∧ Guard a.tab u M A₀ m y) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) M A₀ y s₁ E [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+h.board.new.length ∧
      2*h.board.new.length≤PortBill.physical u.n := by
  obtain ⟨v,z,f,stage⟩ := p.compile ok
  obtain ⟨y,b,j,q,⟨m,u₁,w₁⟩,st,guard,limit⟩ := runContact a hc deg ok busy routes stage
  rw [p.input.last] at st
  refine ⟨y,b,j,(z.seq q).mono ?_,⟨v,m,f,u₁,w₁⟩,st,guard,limit⟩
  unfold allFee fee
  simp only [Nat.mul_assoc];omega

#print axioms runRaw
end Device
end Gauge
end Reopen
end Exit
end PortChart

