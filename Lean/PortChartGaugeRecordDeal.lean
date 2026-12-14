import PortChartGaugeRecordWatch

/-! Each physical edit preserves all earlier letters and stores the donor of the actual current matrix. Input is a consumed cursor and remaining list; there is no oracle for the entry. -/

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
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem actualRecorded (a : Recipe .rect (2*l) (4*l+1)) (hc : required a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (new : k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g ks)
    (live : Live a.tab u s₀ x₀) (size : ∀i∈g.axes,i<PortBill.physical u.n)
    (pre : agrees g.M (eval s₀) g.rows g.cols)
    (inp : Ready u (query (reserve h.board) k) x₀ (opposite g (reserve h.board) k))
    (addr : Address a.tab u M A₀ P₀ x₀) (g₀ : Gap a.tab u M A₀ x₀)
    (save : Saved a.tab u x₀ (P₀+7*d+7) E) (mask : x₀.index 27=M)
    (small : d<PortBill.physical u.n) :
    let v := reserve h.board
    ∃ y s₁ j r, Runs sc u (LogCmd.act a) x₀ y (tariff a u.n c₀ deg j+LogCmd.cost u.n) ∧
      Observed a.tab u g v k r s₀ s₁ x₀ y j M A₀ d ∧ selector h g k=some r ∧
      Pivot g v k r ∧ visit v (selector h) g k=clear g v k r := by
  obtain ⟨r,choice,p,done⟩ := Heritage.touchesContact ok busy new reach
  obtain ⟨before,_,rfl⟩ := reach
  have now := (tour ok.vault (selector h) before).vault
  obtain ⟨y,s₁,j,exec,out⟩ := watched a hc deg now p new choice live size pre inp addr g₀ save mask small
  exact ⟨y,s₁,j,r,exec,out,choice,p,done⟩

theorem dealRecorded (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (new : k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks))
    (st : Scene a.tab u g (reserve h.board) M A₀ x₀ s₀ J (k::ks))
    (anchor : Anchor a.tab u x₀ J (J+7*(k::ks).length))
    (addr : Address a.tab u M A₀ P₀ x₀)
    (pointer : J=P₀+7*d) (small : d<PortBill.physical u.n) :
    let g' := visit (reserve h.board) (selector h) g k
    ∃ y s₁ j steps, Runs sc u (LogCmd.body a) x₀ y steps ∧
      steps+2≤charge a u.n c₀ deg 1 j+LogCmd.cost u.n ∧
      Guard a.tab u M A₀ x₀ y ∧ Scene a.tab u g' (reserve h.board) M A₀ y s₁ (J+7) ks ∧
      Anchor a.tab u y (J+7) (J+7+7*ks.length) ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+1 ∧
      (∀i,i<d→y.index (A₀+i)=x₀.index (A₀+i)) ∧
      ∃r,y.index (A₀+d)=r+1 ∧ selector h g k=some r ∧ r∈(rack h.board).axes := by
  have here:=pointer
  have hn : 0<u.n := by
    have nz := Nat.lt_of_lt_of_le st.live.live.positive st.live.live.narrow
    unfold PortBill.physical at nz;omega
  have f := st.gap
  obtain ⟨m,p,ch,advanced,req,mask⟩ := PortGauge.Deck.preparePointer sc f st.live anchor st.cards.1
  have g₀ := ch.guard f
  have lo := f.lo
  have room := f.hi
  have saved : Saved a.tab u m (J+7) (J+7+7*ks.length) := by
    refine ⟨advanced,?_⟩
    rw [g₀.keep _ (Nat.le_refl _) (by omega) (.inl (by omega)),st.saved.stop,List.length_cons];omega
  have start : Saved a.tab u m (P₀+7*d+7) (J+7+7*ks.length) := by rw [←here];exact saved
  obtain ⟨v,b,j,r,act,obs,choice,piv,eq⟩ := actualRecorded a (Nat.le_refl _) deg ok busy new reach
    (ch.buffer f st.live) st.size st.matrix req (addr.move f g₀) (g₀.gap f) start mask small
  have g₁:=obs.guard
  have fixed:=obs.fixed
  have g₂ := g₀.trans g₁
  have layout : Layout g (clear g (reserve h.board) k r) := runLayout g (reserve h.board) k r (support (reserve h.board) k g.axes)
  have before : Scene a.tab u (clear g (reserve h.board) k r) (reserve h.board) M A₀ v b (J+7) ks :=
    ⟨g₂.gap f,obs.buffer,by rw [layout.axes];exact st.size,obs.matrix,
      st.cards.2.move layout (g₂.still f),saved.move (g₀.gap f) g₁ fixed⟩
  obtain ⟨y,z,w₀,nextAnchor⟩ := PortGauge.Deck.steerRun sc before.saved
    before.live.live.factors.dim
  obtain ⟨g₃,after⟩ := before.refresh w₀
  dsimp only
  rw [eq]
  have bot:=PortGauge.Deck.floor a.tab u.n
  refine ⟨y,b,j,_,(p.seq act).seq z,?_,g₂.trans g₃,after,nextAnchor,obs.budget,?_,r,?_,
    choice,ok.vault.scope _ piv.key _ piv.inside⟩
  · have :=next a hn hc deg j
    omega
  · intro i hi
    rw [w₀.same _ (by omega),obs.past _ hi,ch.fixed _ (by omega) (by omega) (by omega)]
  rw [w₀.same _ (by omega),obs.letter]

#print axioms actualRecorded
#print axioms dealRecorded

end Device
end Gauge
end Reopen
end Exit
end PortChart
