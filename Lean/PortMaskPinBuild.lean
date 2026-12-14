import PortMaskPinWalk
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Preserve mask addresses through the two endpoint passes. -/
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

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}


open PortGauge.Trim (ptrs)
variable {ks : List Nat} {D : Nat}

open PortGauge.Reroll (control)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem buildWithPins (sc : Scalars P) (p : Plan t u P₀ M A J x ps) (live : Live t u s x)
    (a₀ : Saved t u x (P₀+3*xs.length) (P₀+5*xs.length))
    (data : words (tape x) (P₀+3*xs.length) xs)
    (bounded : ∀e∈xs,e.1<physical u.n ∧ e.2<physical u.n)
    (short : 2*xs.length≤physical u.n) (sel : Chosen a m ps xs)
    (free : Vacant (eval s) ps) (count : ks.length=ps.length) (pins : ptrs x (physical u.n) J D ks) :
    ∃ y, Runs sc u (command t) x y (total (physical u.n) xs.length ps.length) ∧
      Done t u P₀ M J x y ps xs ∧ InputState t u s M A J y a m ps ∧ ptrs y (physical u.n) J D ks := by
  have bot := PortGauge.Deck.floor t u.n
  have lo := p.bot
  have bank := p.bank
  have rest := p.rest
  have hi := p.start
  obtain ⟨v,b,l,saved,h,vend,keep⟩ := readRun sc a₀ live.live.factors.dim p.control lo (by omega)
    bank hi data bounded
  obtain ⟨w,r,f,d,c,pin⟩ := walkPins sc u h (p.raw.keep
    (fun k a=>l.keep k (by omega) (by omega) (by omega))) sel (by omega) rfl count
      (pins.move (fun k a _=>l.keep k (by omega) (by omega) (by omega)))
  obtain ⟨y,z,g,raw⟩ := restoreRun sc u d
  have stamp (k : Nat) (a : k<11 ∨ 49≤k) (b : k<P₀ ∨ M+physical u.n≤k)
      (e : k<J ∨ J+7*ps.length≤k) : y.index k=v.index k := (g.keep _ (by omega) (by omega)).trans
        (f.keep _ (by omega) (by omega) e)
  have safe : Seal t u P₀ M J (J+7*ps.length) x y := by
    refine ⟨?_,g.field.trans (f.field.trans l.field),g.val.trans (f.val.trans l.val),
      g.res.trans (f.res.trans l.res)⟩
    intro k a b q w j
    refine (stamp k a q j).trans ?_
    by_cases e : k<P₀ ∨ control t u.n+14≤k
    · exact l.keep k a b e
    exact keep k (by omega) (by omega)
  have save : Saved t u y J (J+7*ps.length) :=
    ⟨(stamp _ (by omega) (by omega) (by omega)).trans saved.cursor,
      (stamp _ (by omega) (by omega) (by omega)).trans saved.stop⟩
  have cards' : cards (physical u.n) M A y a m J ps :=
    c.move ⟨fun k a _=>g.keep k (by omega) (by omega),g.val⟩
  exact ⟨y,(b.seq r).seq z,⟨safe,(safe.keep _ (by omega) (by omega) (by omega)
    (by omega) (by omega)).trans p.sentinel,save,raw,
    (stamp _ (by omega) (by omega) (by omega)).trans vend⟩,safe.input p live save cards' free,
    pin.move (fun k a _=>g.keep _ (by omega) (by omega))⟩

#print axioms buildWithPins
end Seed
end PortTwin
