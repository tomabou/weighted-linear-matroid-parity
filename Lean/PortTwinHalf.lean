import PortTwinRead
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One dispatch. The field rank vectors, the dispatch tag, the
mask polarity and the cursor reload are all calculated at run time. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

def edit (col : Bool) (a : Tags Nat) (m : Nat→Nat) (p : Gate Nat) (s : Store F) :=
  StencilTwin.op (eval s) p.mark col (donor col a m p) (target col p)

def ring (B : Recipe .rect (2*l) (4*l+1)) (col : Bool) :=
  lift (StencilTwin.cmd B.tab col) ;;ₚ lift (PortDispatch.cmd B)
def half (B : Recipe .rect (2*l) (4*l+1)) (col : Bool) :=
  (reader col ;;ₚ ring B col) ;;ₚ steer B.tab
def halfFee (B : Recipe .rect (2*l) (4*l+1)) (n j : Nat) :=
  readFee (physical n)+PortClip.amount B n j+steerFee (physical n)

structure Cursor (t : Table) (u : Input F P) (s : Store F) (M A J E : Nat)
    (x : Ctrl F P) : Prop where
  gap : Gap t u M A x
  live : Live t u s x
  saved : Saved t u x J E
  anchor : Anchor t u x J E

theorem ringRun (B : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P) (col : Bool)
    (b : Live B.tab u s x) (h : StencilTwin.Ready (physical u.n) p.mark
      (donor col a m p) (target col p) (tape x)) :
    ∃ y s₁ j, Runs sc u (ring B col) x y (PortClip.amount B u.n j) ∧
      FiveStoreBudget.tick (width u.n) s (edit col a m p s)=some (s₁,j) ∧
      Returned B.tab u s₁ x y := by
  obtain ⟨v,e,g⟩ := StencilTwin.run col h b (PortDispatch.capacity u.n)
  obtain ⟨w,s₁,j,op,d,f,k⟩ := PortDispatch.rank B u.n g.buffer g.args g.tag
  have first := liftRun sc u (x:=x) e
  have last := liftRun sc u (x:=pack x v x.pc) d
  exact ⟨_,s₁,j,(first.seq last).mono (by unfold PortClip.amount;omega),op,f,g.frame.trans k,rfl,rfl⟩

theorem loadCursor (sc : Scalars P) (g : Gap t u M A x)
    (b : Live t u s x) (q : Saved t u x J E) :
    ∃ y, Runs sc u (steer t) x y (steerFee (physical u.n)) ∧
      Guard t u M A x y ∧ Cursor t u s M A J E y := by
  obtain ⟨y,e,fix,r⟩ := PortGauge.Deck.steerRun sc q b.live.factors.dim
  have v : Changes t u M x y := PortGauge.Deck.spare fix
  have h := v.guard g
  exact ⟨y,e,h,h.gap g,v.buffer g b,q.move g h (PortGauge.Deck.sameKey fix),r⟩

theorem halfRun (B : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P) (col : Bool)
    (h : Cursor B.tab u s M A J E x) (c : Card (physical u.n) M A x a m p J) :
    ∃ y s₁ j, Runs sc u (half B col) x y (halfFee B u.n j) ∧
      FiveStoreBudget.tick (width u.n) s (edit col a m p s)=some (s₁,j) ∧
      Guard B.tab u M A x y ∧ Cursor B.tab u s₁ M A J E y := by
  obtain ⟨v,d,q,ptr,r⟩ := readRun sc col h.gap h.live.live.factors.dim h.anchor c
  have first := q.guard h.gap
  have here := first.gap h.gap
  obtain ⟨w,s₁,j,e,op,done⟩ := ringRun B sc col (q.buffer h.gap h.live) r
  obtain ⟨next,fixed⟩ := PortGauge.Deck.returned done here
  have saved := (h.saved.move h.gap first ptr).move here next fixed
  obtain ⟨y,k,last,post⟩ := loadCursor sc (next.gap here) done.buffer saved
  exact ⟨y,s₁,j,(d.seq e).seq k,op,(first.trans next).trans last,post⟩

#print axioms ringRun
#print axioms halfRun
end PortTwin

