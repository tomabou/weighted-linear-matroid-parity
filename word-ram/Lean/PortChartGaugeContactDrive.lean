import PortChartGaugeAssemble
import PortChartContactPosition

/-! The very same compiled post-pivot program supports arbitrary signed active forests. No forward-only traversal or chronological stock assumption is used. -/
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

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem actualContact (a : Recipe .rect (2*l) (4*l+1)) (hc : required a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (new : k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g ks)
    (live : Live a.tab u s₀ x₀) (size : ∀i∈g.axes,i<PortBill.physical u.n)
    (pre : agrees g.M (eval s₀) g.rows g.cols)
    (inp : Ready u (query (reserve h.board) k) x₀ (opposite g (reserve h.board) k)) :
    let v := reserve h.board
    ∃ y s₁ j r, Runs sc u (program a) x₀ y (tariff a u.n c₀ deg j) ∧
      Updated a.tab u g v k r s₀ s₁ x₀ y j ∧ selector h g k=some r ∧
      Pivot g v k r ∧ visit v (selector h) g k=clear g v k r := by
  obtain ⟨r,choice,p,done⟩ := Heritage.touchesContact ok busy new reach
  obtain ⟨before,_,rfl⟩ := reach
  have now := (tour ok.vault (selector h) before).vault
  obtain ⟨y,s₁,j,exec,out⟩ := invoked a hc deg now p new choice live size pre inp
  exact ⟨y,s₁,j,r,exec,out,choice,p,done⟩

theorem dealContact (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (new : k∈h.board.new)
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
  obtain ⟨v,b,j,r,act,d,_,_,eq⟩ := actualContact a (Nat.le_refl _) deg ok busy new reach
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

theorem playContact (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (new : ∀k∈ks,k∈h.board.new)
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
      dealContact a hc deg ok busy (new _ List.mem_cons_self) reach st anchor
    obtain ⟨y,e,r,run,w,scene,pay⟩ :=
      ih (fun _ u=>new _ (List.mem_cons_of_mem _ u)) (onward h reach) next atTop
    have seq := Runs.again start first run
    refine ⟨y,e,j+r,seq.mono ?_,pass.trans w,?_,?_⟩
    · rw [List.length_cons,tally];omega
    · rw [List.length_cons,show J+7*(ks.length+1)=J+7+7*ks.length by omega]
      exact scene
    rw [Nat.add_mul,List.length_cons];omega

theorem initialContact (ok : h.Contact sc u) :
    Reached (reserve h.board) (selector h) (rack h.board) (rack h.board) h.board.new := by
  refine ⟨h.board.old,?_,?_⟩
  · exact List.reverse_reverse _
  exact (Heritage.skips _ _ (fun _ m=>Heritage.notNewContact ok m)).symm

theorem endChartContact (ok : h.Contact sc u) (routes : Nat→List Nat) :
    Heritage.post h routes=traverse (reserve h.board) (selector h) (rack h.board) h.board.new := by
  rw [Heritage.postEq,sweep]
  have eq : (reserve h.board).cs.reverse=h.board.old++h.board.new := List.reverse_reverse _
  have off : traverse (reserve h.board) (selector h) (rack h.board) h.board.old=rack h.board :=
    Heritage.skips _ _ (fun _ m=>Heritage.notNewContact ok m)
  rw [eq,traverse,List.foldl_append]
  unfold traverse at off
  rw [off]
  rfl

theorem executeContact (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (st : Scene a.tab u (rack h.board) (reserve h.board) M A₀ x₀ s₀ J h.board.new) :
    ∃ y s₁ j, Runs sc u (full a) x₀ y (debit a u.n c₀ deg h.board.new.length j) ∧
      Guard a.tab u M A₀ x₀ y ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board)
        M A₀ y s₁ (J+7*h.board.new.length) [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+h.board.new.length := by
  obtain ⟨m,p,a₀,b⟩ := PortGauge.Deck.steerRun sc st.saved st.live.live.factors.dim
  obtain ⟨f,q⟩ := st.refresh a₀
  obtain ⟨y,s₁,j,walk,guard,scene,budget⟩ :=
    playContact a hc deg ok busy (fun _ m=>m) (initialContact ok) q b
  rw [endChartContact ok routes]
  exact ⟨y,s₁,j,p.seq walk,f.trans guard,scene,budget⟩

theorem runContact (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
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
  obtain ⟨y,s₁,j,q,hold,paid,guard⟩ := executeContact a hc deg ok busy routes scene
  refine ⟨y,s₁,j,(z.seq q).mono (billed a _ _ _ _ _ hn (by omega)),⟨m,f,hold⟩,paid,guard,?_⟩
  rw [orders,List.length_append] at limit
  omega

#print axioms actualContact
#print axioms executeContact
#print axioms runContact
end Device
end Gauge
end Reopen
end Exit
end PortChart

