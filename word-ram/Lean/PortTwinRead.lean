import PortTwinCard
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Load one gate from the resident card strip. The two passes may
be separated by a full cache/materialization cycle: neither depends
on any transient low register from the other. -/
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

def pull (col rev : Bool) : List Atom :=
  [.mov 23 (if col then 36 else 30),.mov 28 (if col=rev then 25 else 24),.mov 29 28]
def choose (col : Bool) := fork (.le 28 29) (block (pull col false)) (block (pull col true))
def reader (col : Bool) := (PortGauge.Deck.fields ;;ₚ PortGauge.Deck.copy) ;;ₚ choose col
def readFee (N : Nat) := 19+(N*11+1)+5

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem pullRun (sc : Scalars P) (u : Input F P) (col : Bool) (h : Aligned N a m p x)
    (safe : 49≤x.index 27) :
    ∃ y, Runs sc u (choose col) x y 5 ∧ Untouched x y 11 44 ∧
      StencilTwin.Ready N p.mark (donor col a m p) (target col p) (tape y) := by
  let y := after sc x (pull col (!p.tipRow))
  have keep (i : Nat) (hi : i≠23 ∧ i≠28 ∧ i≠29) : y.index i=x.index i := by
    simp only [y,pull,after,act];repeat rw [set_ne _ _ (by omega)]
  have dest : y.index 28=target col p := by
    cases col <;> cases v : p.tipRow <;>
      simp [y,pull,after,act,setI,put,h.tip,h.bud,tip,bud,target,v]
  refine ⟨y,?_,⟨fun i h=>keep _ (by omega),rfl,rfl,rfl⟩,
    ⟨?_,?_,dest,dest,h.donor col,h.target col⟩⟩
  · unfold y choose
    cases e : !p.tipRow
    · have ok : test x (.le 28 29) := by rw [test,h.mode,h.zero,e];decide
      exact (Runs.yes ok (straight sc u x (pull col false)) (block (pull col true))).mono (by simp [pull])
    have ok : ¬test x (.le 28 29) := by rw [test,h.mode,h.zero,e];decide
    exact Runs.no ok (straight sc u x (pull col true)) (block (pull col false))
  · have base := keep 27 (by decide)
    refine ⟨by change 27≤y.index 27;omega,?_⟩
    intro i hi
    change y.index (y.index 27+i)=_
    rw [base,keep _ (by omega)]
    exact h.bits.data i hi
  change y.index 23=_
  cases col <;> simp [y,pull,after,act,setI,put,h.origin,h.image,donor]

theorem readRun (sc : Scalars P) (col : Bool) (g : Gap t u M A x)
    (dim : x.index 1=physical u.n) (r : Anchor t u x J E)
    (card : Card (physical u.n) M A x a m p J) :
    ∃ y, Runs sc u (reader col) x y (readFee (physical u.n)) ∧
      Changes t u M x y ∧ y.index (key t u.n)=x.index (key t u.n) ∧
      StencilTwin.Ready (physical u.n) p.mark (donor col a m p) (target col p) (tape y) := by
  have lo := g.low
  have bnd := g.lo
  obtain ⟨v,e,h,_,_,f⟩ := PortGauge.Deck.fieldsRun sc r (by have := card.low;omega)
  have change : Changes t u M x v := PortGauge.Deck.spare h
  have c := card.keep ((change.guard g).still g)
  have dim' := (h.same 1 (by decide)).trans dim
  obtain ⟨w,hp,d⟩ := PortGauge.Deck.copyRun sc u (c.sourceOf f lo dim')
  have m27 := (d.patch.keep 27 (by decide) (.inl (by omega))).trans (f.mask.trans c.scratch)
  obtain ⟨y,act,fix,data⟩ := pullRun sc u col (c.aligned f lo d) (by omega)
  have low := PortGauge.Deck.floor t u.n
  refine ⟨y,(e.seq hp).seq act,(change.trans d.patch.changes).trans (PortGauge.Deck.spare fix),?_,data⟩
  rw [fix.same _ (by omega),d.patch.keep _ (by omega) (.inl (by omega)),h.same _ (by omega)]

#print axioms pullRun
#print axioms readRun
end PortTwin

