import PortChartGaugeGeometry

/-! The immutable raw coordinate lists supply a complete gauge deck only after the physical depth pass. Prices are read for live axes alone; nothing is imposed on unused price slots or unused matrix entries. -/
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

def GeometryList (u : Input F P) (g : Tray F) (w : Books P) (M A S : Nat) (x : Ctrl F P) :
    Nat→List Nat→Prop
  | _,[] => True
  | J,k::ks => Geometry (PortBill.physical u.n) M A S x (query w k) (opposite g w k) J ∧
       GeometryList u g w M A S x (J+7) ks

structure Display (t : TensorBlocks.Table) (u : Input F P) (g : Tray F) (w : Books P)
    (M A S D : Nat) (x : Ctrl F P) (s : Store F) (J : Nat) (ks : List Nat) : Prop where
  gap : Gap t u M A x
  live : Live t u s x
  size : ∀i∈g.axes,i<PortBill.physical u.n
  matrix : agrees g.M (eval s) g.rows g.cols
  signed : ∀i∈g.axes,PortGauge.Cache.raw x D i=w.p i
  cards : GeometryList u g w M A S x J ks
  saved : Saved t u x J (J+7*ks.length)

theorem Display.cardsReady (d : Display t₀ u g w M A₀ S D x₀ s₀ J ks)
    (v : Vault sc u g w) (sub : ks⊆w.cs)
    (f : PortGauge.Cache.Frame x₀ y₀ S (PortBill.physical u.n))
    (stored : PortGauge.Cache.Stored y₀ (PortBill.physical u.n) S
      (PortGauge.Cache.raw x₀ D) (Spine.depths w)) :
    Cards u g w M A₀ y₀ J ks := by
  have size := d.size
  have mask := d.cards
  have exactPrice := d.signed
  have lo := d.gap.low
  clear d
  induction ks generalizing J with
  | nil => trivial
  | cons k ks ih =>
    have m := sub List.mem_cons_self
    have t := v.scope _ m _ (exclusive v m).2
    refine ⟨mask.1.activate lo ?_ ?_ (fun _ l=>f.ix _ (by unfold PortGauge.Cache.fixed;omega)),
      ih (fun _ a=>sub (List.mem_cons_of_mem _ a)) mask.2⟩
    · intro i mi
      have atI := oppositeAxis mi
      rw [stored.score _ (size _ atI),exactPrice _ atI]
      rfl
    change PortGauge.Deck.value y₀ (PortGauge.Cache.upper S (tip w k))=_
    rw [stored.target _ (size _ t),exactPrice _ t]
    rfl

theorem Display.activate (d : Display t₀ u g w M A₀ S D x₀ s₀ J ks)
    (v : Vault sc u g w) (sub : ks⊆w.cs)
    (f : PortGauge.Cache.Frame x₀ y₀ S (PortBill.physical u.n))
    (stored : PortGauge.Cache.Stored y₀ (PortBill.physical u.n) S
      (PortGauge.Cache.raw x₀ D) (Spine.depths w)) :
    Scene t₀ u g w M A₀ y₀ s₀ J ks := by
  have ceiling := StencilPivotWindow.ceiling t₀
  have low := PortGauge.Deck.floor t₀ u.n
  have high := d.gap.top
  have limit := d.gap.hi
  have space := d.gap.lo
  refine ⟨⟨d.gap.lo,d.gap.hi,?_⟩,StencilPivotWindow.keep d.live ?_ (fun i _=>congrFun f.field i),
    d.size,d.matrix,d.cardsReady v sub f stored,
    ⟨(f.ix _ (by unfold PortGauge.Cache.fixed;omega)).trans d.saved.cursor,
     (f.ix _ (by unfold PortGauge.Cache.fixed;omega)).trans d.saved.stop⟩⟩
  · rw [f.ix _ (by unfold PortGauge.Cache.fixed;omega)];exact high
  intro i h
  change i<7 ∨ i=9 ∨ StencilPort.header t₀≤i ∧ i<PortGauge.Deck.key t₀ u.n ∨
    x₀.index (StencilPort.header t₀+1)≤i at h
  exact f.ix _ (by unfold PortGauge.Cache.fixed;omega)

#print axioms Display.activate
end Device
end Gauge
end Reopen
end Exit
end PortChart

