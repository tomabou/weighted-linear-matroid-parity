import PortSeedRoom
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Raw restored labels and the hardware end-of-walk pointer. -/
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

open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortChart.Exit (Harvest)
open StencilClipSpec (agrees)
open PeelArray (Block)
open RollCode (Tape)
variable {R C L : List Nat} {h : Harvest F P} {Y : Tape F}

def flat : Pairs → List Nat
  | [] => []
  | (i,j)::xs => i::j::flat xs

theorem sizeFlat (xs : Pairs) : (flat xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    obtain ⟨i,j⟩ := q
    rw [flat,List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem permFlat (xs : Pairs) : (flat xs).Perm (xs.map Prod.fst++xs.map Prod.snd) := by
  induction xs with
  | nil => exact .refl _
  | cons q xs ih =>
    obtain ⟨i,j⟩ := q
    simp only [flat,List.map_cons,List.cons_append]
    exact .cons _ ((List.Perm.cons _ ih).trans List.perm_middle.symm)

theorem blockFlat (w : words (tape x) b xs) : Block x.index b (flat xs) := by
  induction xs generalizing b with
  | nil => trivial
  | cons q xs ih =>
    obtain ⟨i,j⟩ := q
    exact ⟨w.1,w.2.1,ih w.2.2⟩

structure Raw (t : Table) (u : Input F P) (x : Ctrl F P) (L : List Nat) : Prop where
  block : Block x.index (queueBase t u) L
  start : x.index (control t u.n+12)=queueBase t u
  stop : x.index (control t u.n+13)=queueBase t u+L.length
  short : L.length≤physical u.n

theorem Done.raw (v : Done t u (queueBase t u) (scratch t u) J x y ps xs)
    (p : Plan t u (queueBase t u) (scratch t u) A J x ps)
    (short : 2*xs.length≤physical u.n) : Raw t u y (flat xs) := by
  have lo := p.bot
  have mid := p.rest
  have first := p.bank
  have top := p.start
  have bot := PortGauge.Deck.floor t u.n
  refine ⟨blockFlat v.data,(v.keep _ (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans p.control.queue,?_,?_⟩
  · rw [sizeFlat,v.endWord]
  rw [sizeFlat];exact short

theorem Raw.keep (r : Raw t u x L)
    (a : ∀ k,queueBase t u≤k → k<scratch t u → y.index k=x.index k)
    (b : ∀ k,control t u.n+12≤k → k≤control t u.n+13 → y.index k=x.index k) :
    Raw t u y L := by
  have l := r.short
  exact ⟨r.block.copy (fun k m h=>a k m (by unfold scratch;omega)),
    (b _ (by omega) (by omega)).trans r.start,(b _ (by omega) (by omega)).trans r.stop,l⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem restoredOld (nd : (R++C).Nodup) (only : ParityNonzero.Only (eval s) R C m)
    (bound : ∀i∈R++C,i<N) (arr : xs.Perm (R.map (fun i=>(i,m i)))) :
    (flat xs).Perm (R++C) ∧ (∀e∈xs,e.1<N ∧ e.2<N) := by
  have rows : (xs.map Prod.fst).Perm R := by simpa [Function.comp_def] using arr.map Prod.fst
  have cols : (xs.map Prod.snd).Perm C := by
    apply List.Perm.trans _ (PortForcedMatch.begin nd only).paired.symm
    simpa [Function.comp_def] using arr.map Prod.snd
  exact ⟨(permFlat xs).trans (rows.append cols),
    fun e h=>⟨bound _ (List.mem_append_left _ (rows.subset (List.mem_map_of_mem h))),
      bound _ (List.mem_append_right _ (cols.subset (List.mem_map_of_mem h)))⟩⟩

#print axioms blockFlat
#print axioms Done.raw
#print axioms restoredOld
end Seed
end PortTwin
