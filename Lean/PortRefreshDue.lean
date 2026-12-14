import PortRefreshContact

/-! The signed cap input is obtained by dereferencing the final
selected leaf at 101, not by supplying a numerical deadline. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}
open PortClip (Encounter Offered)
variable {ys : List Nat}
open PortSignedCap (Pack Placement BankSafe Advanced beforeContact contactTime)
open PortChart.Exit (Network Ports)
open RollKernel (Recipe)
open PortNativePC (beginAt)
open PortTracked (body)
open PortController (step)
open ParityGuard (Closed)
variable {slots : Nat→Nat} {e : Nat×Nat} {δ : Lex P} {K : Nat}
open PortDeadlineMerge (key)

def fetchCost := block [.mov 12 101,.lit 13 10] ;;ₚ twin false

structure Fetched (x y : Ctrl F P) : Prop where
  fix : ∀ i,i≠12→i≠13→y.index i=x.index i
  field : y.field=x.field
  res : y.result=x.result
  vals : ∀ i,i≠10→i≠11→y.value i=x.value i
  cost : contactTime y=key x (x.index 101)

theorem fetchRun (sc : Scalars P) (u : Input F P) (hi : 128≤x.index 101) :
    ∃ y,Runs sc u fetchCost x y 10 ∧ Fetched x y := by
  let b : List Atom := [.mov 12 101,.lit 13 10]
  let z := after sc x b
  have l : z.index 12=x.index 101 := rfl
  have r₀ : z.index 13=10 := rfl
  obtain ⟨y,c,f⟩ := twinRun sc u false l r₀ (by omega)
  refine ⟨y,(straight sc u x b).seq c,?_,f.field,f.res,fun _ a l=>f.vals _ (by omega),?_⟩
  · intro i m n
    rw [f.keep _ m n]
    simp [z,b,after,act,setI,put,m,n]
  exact f.copy

theorem Fetched.chart (g : Fetched x y)
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ :=
  keepPrices h wide (fun _ h=>g.fix _ (by omega) (by omega)) g.field g.res

theorem Fetched.plan (g : Fetched x y)
    (h : Plan t u R x r a) (wide : 128≤header t) :
    Plan t u R y r a := by
  have := h.geo wide
  refine h.relocated (fun _ v=>g.fix _ (by omega) (by omega)) ?_
  intro i m
  refine Eq.trans ?_ (h.prices _ m)
  unfold key
  rw [g.vals _ (by unfold ptr;omega) (by unfold ptr;omega),
    g.vals _ (by unfold ptr;omega) (by unfold ptr;omega)]

theorem Fetched.pair (g : Fetched x y) : PortClockShift.pair y=PortClockShift.pair x := by
  rw [PortClockShift.pair,g.fix _ (by decide) (by decide),g.fix _ (by decide) (by decide)]
  rfl

#print axioms fetchRun
#print axioms Fetched.chart
#print axioms Fetched.plan
#print axioms Fetched.pair

end PortRefresh
