import PortChartGaugeRecordDeal

/-! A prefix-interpreted write history for the physical while loop, charging the alignment only once per freshly selected gate. -/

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

variable [DecidableEq P]

def Written (h : Harvest F P) (g : Tray F) (ks : List Nat) (A : Nat) (x : Ctrl F P) :=
  ∀ (pre : List Nat) k suf,ks=pre++k::suf →
    ∃r,x.index (A+pre.length)=r+1 ∧
      selector h (traverse (reserve h.board) (selector h) g pre) k=some r ∧
      r∈(rack h.board).axes

omit [DecidableLE P] in
theorem Written.cons (next : Written h (visit (reserve h.board) (selector h) g k) ks
    (A₀+(d+1)) y₀)
    (here : ∃r,x₀.index (A₀+d)=r+1 ∧ selector h g k=some r ∧ r∈(rack h.board).axes)
    (past : ∀i,i<d+1→y₀.index (A₀+i)=x₀.index (A₀+i)) :
    Written h g (k::ks) (A₀+d) y₀ := by
  intro pre a suf eq
  cases pre with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at eq
    rw [←eq.1,List.length_nil,Nat.add_zero,past _ (by omega)]
    exact here
  | cons j pre =>
    simp only [List.cons_append,List.cons.injEq] at eq
    rw [←eq.1,List.length_cons,show A₀+d+(pre.length+1)=A₀+(d+1)+pre.length by omega]
    exact next _ _ _ eq.2

variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem playRecorded (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (new : ∀k∈ks,k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g ks)
    (st : Scene a.tab u g (reserve h.board) M A₀ x₀ s₀ J ks)
    (anchor : Anchor a.tab u x₀ J (J+7*ks.length))
    (addr : Address a.tab u M A₀ P₀ x₀) (pointer : J=P₀+7*d)
    (small : d+ks.length≤PortBill.physical u.n) :
    ∃ y s₁ j, Runs sc u (LogCmd.repeatCmd a) x₀ y
      (charge a u.n c₀ deg ks.length j+1+LogCmd.cost u.n*ks.length) ∧
      Guard a.tab u M A₀ x₀ y ∧
      Scene a.tab u (traverse (reserve h.board) (selector h) g ks) (reserve h.board)
        M A₀ y s₁ (J+7*ks.length) [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+ks.length ∧
      (∀i,i<d→y.index (A₀+i)=x₀.index (A₀+i)) ∧ Written h g ks (A₀+d) y := by
  induction ks generalizing J g x₀ s₀ d with
  | nil =>
    have stop : PortChart.test x₀ (.le 42 41) := by rw [PortChart.test,anchor.stop,anchor.cursor];simp
    refine ⟨x₀,s₀,0,(Runs.stop sc u stop (LogCmd.body a)).mono (by omega),Guard.refl _,st,by simp,fun _ _=>rfl,?_⟩
    intro pre k suf e
    have := congrArg List.length e
    simp only [List.length_nil,List.length_append,List.length_cons] at this
    omega
  | cons k ks ih =>
    have start : ¬PortChart.test x₀ (.le 42 41) := by rw [PortChart.test,anchor.stop,anchor.cursor,List.length_cons];omega
    rw [List.length_cons] at small
    obtain ⟨m,b,j,num,first,bound,pass,next,atTop,cost,prev,head⟩ :=
      dealRecorded a hc deg ok busy (new _ List.mem_cons_self) reach st anchor addr pointer (by omega)
    obtain ⟨y,e,r,run,w,scene,pay,kept,built⟩ :=
      ih (fun _ u=>new _ (List.mem_cons_of_mem _ u)) (onward h reach) next atTop
        (addr.move st.gap pass) (d:=d+1) (by omega) (by omega)
    have seq := Runs.again start first run
    refine ⟨y,e,j+r,seq.mono ?_,pass.trans w,?_,?_,fun i e=>(kept i (by omega)).trans (prev i e),
      built.cons head kept⟩
    · rw [List.length_cons,tally,Nat.mul_succ];omega
    · rw [List.length_cons,show J+7*(ks.length+1)=J+7+7*ks.length by omega]
      exact scene
    rw [Nat.add_mul,List.length_cons];omega

theorem executeRecorded (a : Recipe .rect (2*l) (4*l+1)) (hc : quota a≤c₀) (deg : Nat)
    (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (st : Scene a.tab u (rack h.board) (reserve h.board) M A₀ x₀ s₀ J h.board.new)
    (addr : Address a.tab u M A₀ J x₀) (small : h.board.new.length≤PortBill.physical u.n) :
    ∃ y s₁ j, Runs sc u (LogCmd.full a) x₀ y
      (debit a u.n c₀ deg h.board.new.length j+LogCmd.cost u.n*h.board.new.length) ∧
      Guard a.tab u M A₀ x₀ y ∧
      Scene a.tab u (Heritage.post h routes) (reserve h.board)
        M A₀ y s₁ (J+7*h.board.new.length) [] ∧
      j*width u.n+FiveStore.width s₁≤FiveStore.width s₀+h.board.new.length ∧ Logged h A₀ y := by
  obtain ⟨m,p,a₀,b⟩ := PortGauge.Deck.steerRun sc st.saved st.live.live.factors.dim
  obtain ⟨f,q⟩ := st.refresh a₀
  obtain ⟨y,s₁,j,walk,guard,scene,budget,_,words⟩ :=
    playRecorded a hc deg ok busy (fun _ m=>m) (initialContact ok) q b
      (addr.move st.gap f) (d:=0) rfl (by simpa)
  rw [endChartContact ok routes]
  refine ⟨y,s₁,j,(p.seq walk).mono (by unfold debit;omega),f.trans guard,scene,budget,?_,?_⟩
  · intro pre k suf eq
    have off : traverse (reserve h.board) (selector h) (rack h.board) h.board.old=rack h.board :=
      Heritage.skips _ _ (fun _ m=>Heritage.notNewContact ok m)
    unfold traverse at off ⊢
    rw [List.foldl_append,off]
    exact words _ _ _ eq
  intro k mk g
  simp only [selector,Spine.first,Spine.pick,ite_eq_right (Heritage.notNewContact ok mk)]

#print axioms playRecorded
#print axioms executeRecorded

end Device
end Gauge
end Reopen
end Exit
end PortChart
