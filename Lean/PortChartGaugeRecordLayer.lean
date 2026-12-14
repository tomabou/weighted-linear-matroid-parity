import PortChartGaugeRecordPlay

/-! Forward the paid cursor logger through the exact score cache and the pre-gauge physical ranges. Addresses are retained by the bytecode framing lemmas. -/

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

open PortGauge.Trim.LogCmd (Address Stamp)
open PortGauge.Trim
variable {P₀ I₀ : Nat}

open PortGauge.Form (Ranges Compiled)
variable {T C L X : Nat}

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem forwarded (q : Address t₀ u M A₀ P₀ x₀)
    (f : Compiled t₀ u x₀ y₀ T L J E)
    (gap : Gap t₀ u M A₀ x₀)
    (low : PortGauge.Reroll.control t₀ u.n+18≤T) (ord : T≤J) :
    Address t₀ u M A₀ P₀ y₀ := by
  obtain ⟨_,_,a,b,c⟩:=f.patch
  have p:=gap.lo
  have l:=q.low
  have hp:=StencilPivotWindow.ceiling t₀
  have hs:=PortGauge.Deck.span t₀ u.n
  have keep (i : Nat) (n : 49≤i) (x : i<T)
      (a' : i<PortGauge.Deck.key t₀ u.n ∨ PortGauge.Deck.key t₀ u.n+2≤i) :
      y₀.index i=x₀.index i := by
    have ok : PortGauge.Form.fixed i := by unfold PortGauge.Form.fixed;omega
    rw [c.ix _ ok (by omega),b.ix _ ok (by omega),a.ix _ ok a']
  exact ⟨(keep _ (by omega) (by omega) (by omega)).trans q.control,
    (keep _ (by omega) (by omega) (by omega)).trans q.log,
    by rw [keep _ (by omega) (by omega) (by omega)];exact q.room,q.low,q.high⟩



variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
variable {R : Nat}

theorem runRecorded (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (p : Staged a.tab u h M A₀ S D x₀ s₀ J)
    (addr : Address a.tab u M A₀ (start h J) x₀) :
    ∃ y s₁ j, Runs sc u (LogCmd.drive a) x₀ y
      (fee a u.n c₀ deg h.board.new.length j+LogCmd.cost u.n*h.board.new.length) ∧
      (∃ m,PortGauge.Cache.Frame x₀ m S (PortBill.physical u.n) ∧ Guard a.tab u M A₀ m y) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board)
        M A₀ y s₁ (start h J+7*h.board.new.length) [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+h.board.new.length ∧
      2*h.board.new.length≤PortBill.physical u.n ∧
      PortShadow.Layer (PortBill.physical u.n) S D h y ∧ Logged h A₀ y := by
  have order : (orders h).Perm (reserve h.board).cs := (List.reverse_perm _).symm
  have new : h.board.new⊆(reserve h.board).cs :=
    fun _ m=>order.subset (List.mem_append_right _ m)
  have limit := count p ok.vault
  have hn := Nat.lt_of_lt_of_le p.chart.live.live.positive p.chart.live.live.narrow
  obtain ⟨m,z,f,b⟩ := PortGauge.Cache.run sc u p.args p.ledger order
  have scene := p.chart.activate ok.vault new f b
  have floor:=PortGauge.Reroll.controlFloor a.tab u.n
  have ceiling:=StencilPivotWindow.ceiling a.tab
  have ad : Address a.tab u M A₀ (start h J) m:=
    ⟨(f.ix _ (by unfold PortGauge.Cache.fixed;omega)).trans addr.control,
      (f.ix _ (by unfold PortGauge.Cache.fixed;omega)).trans addr.log,
      by rw [f.ix _ (by unfold PortGauge.Cache.fixed;omega)];exact addr.room,addr.low,addr.high⟩
  have small : h.board.new.length≤PortBill.physical u.n:=by
    rw [orders,List.length_append] at limit;omega
  obtain ⟨y,s₁,j,q,hold,paid,guard,past⟩ := executeRecorded a hc deg ok busy routes scene ad small
  refine ⟨y,s₁,j,(z.seq q).mono ?_,⟨m,f,hold⟩,paid,guard,?_,?_,past⟩
  · rw [←Nat.add_assoc]
    exact Nat.add_le_add_right (billed a _ _ _ _ _ hn (by omega)) _
  · rw [orders,List.length_append] at limit
    omega
  intro i il
  have eq : PortGauge.Cache.raw y D i=PortGauge.Cache.raw x₀ D i := by
    have := p.args.safe
    rw [PortGauge.Cache.raw,PortGauge.Cache.raw,PortGauge.Deck.value,
      PortGauge.Deck.value,hold.value,f.outside _ (by omega),f.outside _ (by omega)]
  rw [eq,PortGauge.Deck.value,hold.value]
  exact b.score i il

theorem runRawRecorded (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (p : RawBoard a.tab u h M A₀ S D T C L J E X x₀ s₀)
    (pins : PortGauge.Trim.ptrs x₀ (PortBill.physical u.n) J R (orders h))
    (addr : Address a.tab u M A₀ (start h J) x₀)
    (gap : PortGauge.Reroll.control a.tab u.n+18≤T) :
    ∃ y s₁ j,Runs sc u (LogCmd.fromRaw a) x₀ y
      (allFee a u.n c₀ deg h.board.new.length j+LogCmd.cost u.n*h.board.new.length) ∧
      (∃ v m,Compiled a.tab u x₀ v T L (start h J) E ∧
        PortGauge.Form.Booklet v (PortBill.physical u.n) S E A₀ (reserve h.board) J (orders h) ∧
        PortGauge.Trim.ptrs v (PortBill.physical u.n) J R (orders h) ∧
        PortGauge.Cache.Frame v m S (PortBill.physical u.n) ∧ Guard a.tab u M A₀ m y) ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board) M A₀ y s₁ E [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+h.board.new.length ∧
      2*(orders h).length≤PortBill.physical u.n ∧
      PortShadow.Layer (PortBill.physical u.n) S D h y ∧ Logged h A₀ y := by
  obtain ⟨v,z,f,stage,book,pins'⟩ := p.compilePins ok pins
  have ad:=forwarded addr f p.input.gap gap
    (by have :=p.input.rows;have :=p.input.cols;have :=p.input.high;have :=p.input.split;omega)
  obtain ⟨y,b,j,q,⟨m,u₁,w₁⟩,st,guard,_,layer,past⟩ := runRecorded a hc deg ok busy routes stage ad
  rw [p.input.last] at st
  refine ⟨y,b,j,(z.seq q).mono ?_,⟨v,m,f,book,pins',u₁,w₁⟩,st,guard,count stage ok.vault,layer,past⟩
  unfold allFee fee
  simp only [Nat.mul_assoc];omega
#print axioms runRecorded
#print axioms runRawRecorded

end Device
end Gauge
end Reopen
end Exit
end PortChart

