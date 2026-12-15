import PortTwinHalf
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A transaction executes two rank writes, advances the seven-word
cursor and returns the original tail limit. The proof covers the case
where either or both writes trigger a materialization. -/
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

open StencilClipSpec (fresh)
open FiveStoreBudget (tick)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

def inc : List Atom := [.inc 41,.inc 41,.inc 41,.inc 41,.inc 41,.inc 41,.inc 41,.save 40 41]
def body (B : Recipe .rect (2*l) (4*l+1)) := (half B false ;;ₚ half B true) ;;ₚ block inc
def expense (B : Recipe .rect (2*l) (4*l+1)) (n j : Nat) :=
  j*(StencilRepeat.fee B (physical n)+256*(physical n)^2)
def amount (B : Recipe .rect (2*l) (4*l+1)) (n count j : Nat) :=
  count*(2*halfFee B n 0+10)+expense B n j

theorem amount_one (B : Recipe .rect (2*l) (4*l+1)) (n i j : Nat) :
    amount B n 1 (i+j)=halfFee B n i+halfFee B n j+8+2 := by
  unfold amount expense halfFee PortClip.amount StencilEdit.fee
  rw [Nat.add_mul,Nat.one_mul,Nat.zero_mul]
  omega

theorem progress (sc : Scalars P) (h : Cursor t u s M A J E x) :
    ∃ y, Runs sc u (block inc) x y 8 ∧ Guard t u M A x y ∧ Cursor t u s M A (J+7) E y := by
  let y := after sc x inc
  have lo := PortGauge.Deck.floor t u.n
  have f : x.index 40=key t u.n := h.anchor.index
  have v : x.index 41=J := h.anchor.cursor
  have step : y.index (key t u.n)=J+7 := by
    simp [y,inc,after,act,setI,put,f,v]
  have eq (i : Nat) (a : i≠key t u.n) (b : i≠41) : y.index i=x.index i := by
    simp [y,inc,after,act,setI,put,f,a,b]
  have changes : Changes t u M x y := ⟨fun i l d _=>eq _ d (by omega),rfl,rfl,rfl⟩
  have pass := changes.guard h.gap
  refine ⟨y,straight sc u x inc,pass,pass.gap h.gap,changes.buffer h.gap h.live,
    ⟨step,(eq _ (by omega) (by omega)).trans h.saved.stop⟩,
    (eq 40 (by omega) (by decide)).trans f,?_,(eq 42 (by omega) (by decide)).trans h.anchor.stop⟩
  simp [y,inc,after,act,setI,put,f,v,show 41≠key t u.n by omega]

theorem bodyRun (B : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (h : Cursor B.tab u s M A J E x) (c : Card (physical u.n) M A x a m p J)
    (z : fresh (eval s) p.col p.row) :
    ∃ y s₁ s₂ i j, Runs sc u (body B) x y (halfFee B u.n i+halfFee B u.n j+8) ∧
      tick (width u.n) s (StencilTwin.row a (eval s) p)=some (s₁,i) ∧
      tick (width u.n) s₁ (StencilTwin.column a m (eval s₁) p)=some (s₂,j) ∧
      eval s₂=write a m (eval s) p ∧
      Guard B.tab u M A x y ∧ Cursor B.tab u s₂ M A (J+7) E y := by
  obtain ⟨v,s₁,i,one,r,f,w⟩ := halfRun B sc false h c
  obtain ⟨q,s₂,j,two,g,k,last⟩ := halfRun B sc true w (c.keep (f.still h.gap))
  obtain ⟨y,e,d,done⟩ := progress sc last
  exact ⟨y,s₁,s₂,i,j,(one.seq two).seq e,r,g,
    StencilTwin.tick (a:=a) (m:=m) z r g,(f.trans k).trans d,done⟩

#print axioms amount_one
#print axioms bodyRun
end PortTwin

