import PortTwinLoop
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Installation endpoint. Card count, all source bits, all mask
orientations, and the dynamic reset count belong to the same run.
Untouched pairs in the remaining allocation queue stay zero. -/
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

open StencilClipSpec (fresh agrees)
open FiveStore (Mat)
open ParityPeelPass (Before)
open PortClipVacant (Zero Pair)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
    {U V : Mat F} {R C L : List Nat}

structure InputState (t : Table) (u : Input F P) (s : Store F) (M A J : Nat)
    (x : Ctrl F P) (a : Tags Nat) (m : Nat→Nat) (ps : List (Gate Nat)) : Prop where
  gap : Gap t u M A x
  live : Live t u s x
  saved : Saved t u x J (J+7*ps.length)
  deck : cards (physical u.n) M A x a m J ps
  free : Vacant (eval s) ps

structure Output (t : Table) (u : Input F P) (s s₂ : Store F) (M A J : Nat)
    (x y : Ctrl F P) (a : Tags Nat) (m : Nat→Nat) (ps : List (Gate Nat)) (j : Nat) : Prop where
  trace : FiveStoreBudget.run (width u.n) s (ops a m (eval s) ps)=some (s₂,j)
  exact : eval s₂=build a m (eval s) ps
  guard : Guard t u M A x y
  cursor : Cursor t u s₂ M A (J+7*ps.length) (J+7*ps.length) y
  budget : j*width u.n+FiveStore.width s₂≤FiveStore.width s+2*ps.length

theorem run (B : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P)
    (h : InputState B.tab u s M A J x a m ps) (o : ps.Pairwise Before) :
    ∃ y s₂ j, Runs sc u (cmd B) x y (fee B u.n ps.length j) ∧
      Output B.tab u s s₂ M A J x y a m ps j := by
  obtain ⟨z,e,p,v⟩ := loadCursor sc h.gap h.live h.saved
  obtain ⟨y,b,j,k,f,r,g,d⟩ := play B sc v (h.deck.move (p.still h.gap)) h.free o
  have size := FiveStoreBudget.budget f
  obtain ⟨_,left,right,_⟩ := lengths a m (eval s) ps
  rw [left,right,Nat.zero_mul,Nat.add_zero] at size
  exact ⟨y,b,j,e.seq k,f,r,p.trans g,d,size⟩

theorem Output.matrix (h : Output t u s s₂ M A J x y a m ps j)
    (e : agrees U (eval s) R C)
    (d : ∀ p∈ps, a.src p.row∈R) (r : ∀ p∈ps,m (a.src p.row)∈C) :
    agrees (build a m U ps) (eval s₂) (R++ps.map Gate.col) (C++ps.map Gate.row) := by
  rw [h.exact]
  exact StencilTwin.all e d r

theorem Output.quiet (h : Output t u s s₂ M A J x y a m ps j)
    (z : Zero (eval s) L)
    (off : ∀p∈ps,∀k∈L,∀i,Pair k i → i≠p.row ∧ i≠p.col) : Zero (eval s₂) L := by
  rw [h.exact]
  suffices ∀U : Mat F, Zero U L → Zero (build a m U ps) L by exact this _ z
  clear h
  induction ps with
  | nil => exact fun _ q=>q
  | cons p ps ih =>
    intro U q
    exact ih (fun x e=>off x (List.mem_cons_of_mem p e)) _
      (StencilTwin.quiet q (off p List.mem_cons_self))

#print axioms run
#print axioms Output.matrix
#print axioms Output.quiet
end PortTwin

