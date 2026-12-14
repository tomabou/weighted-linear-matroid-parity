import PortEpochAwake
import PortStripsColor
/-! Exact zero-time event under a concrete renumbering of the live
ownership classes. No assumptions on predecessor or gate of idle blocks. -/

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}

structure Scope (a : Desk F P) : Prop where
  sparse : a.shelf.Sparse
  live : ∀{i}, a.s.g.role i=.plus → i∈a.shelf.axes
  injectivePrice : ParityGuard.Unique a.s.g

theorem scope (e : AwakeView a d ms ds) (v : a.LiveState sc) : Scope d := by
  refine ⟨by rw [e.shelf];exact v.sparse,?_,?_⟩
  · intro i p
    rw [e.roles] at p
    rw [e.shelf];exact v.live p
  intro i j p q h
  rw [e.roles] at p q
  rw [e.height] at h
  exact v.injectivePrice _ _ p q h

theorem orient (e : AwakeView a d ms ds) (v : a.Oriented) : d.Oriented := by
  unfold Desk.Oriented
  rw [e.shelf,e.side];exact v

theorem sender (e : AwakeView a d ms ds) (j : Nat) : d.sender j=a.sender j := by
  simp only [Desk.sender,ParityGuard.byList,e.shelf,e.height,e.roles]

theorem samePick (e : AwakeView a d ms ds) (v : a.LiveState sc)
    (m : j∈a.shelf.axes) : d.pick j=a.pick j := by
  unfold Desk.pick
  rw [sender e]
  cases q:a.sender j with
  | none => rfl
  | some i =>
    have act:=(PortZero.sent q).1
    by_cases same : a.s.g.block i=a.s.g.block j
    · simp [same,(e.same (v.live act) m).mpr same]
    simp [same,e.same (v.live act) m]

theorem sameProbe (e : AwakeView a d ms ds) (v : a.LiveState sc) (φ : Role) :
    d.probe φ=a.probe φ := by
  have domain:d.domain φ=a.domain φ:=by unfold Desk.domain;rw [e.shelf,e.roles]
  have eq : d.queries φ=a.queries φ:=by
    unfold Desk.queries;rw [domain]
    suffices ∀xs:List Nat,xs⊆a.shelf.axes → xs.filterMap d.pick=xs.filterMap a.pick from
      this _ (fun _ m=>(List.mem_filter.mp m).1)
    intro xs
    induction xs with
    | nil => exact fun _=>rfl
    | cons j xs ih =>
      intro small
      have q:=samePick e v (small (List.mem_cons_self))
      rw [List.filterMap_cons,List.filterMap_cons,q,ih (fun _ m=>small (List.mem_cons_of_mem _ m))]
  have q : d.test=a.test:=by funext p;unfold Desk.test;rw [e.shelf]
  unfold Desk.probe;rw [eq,q]

theorem samePost (e : AwakeView a d ms ds) (v : a.LiveState sc) :
    post d=post a := by
  unfold PortZero.post Desk.meet Desk.discover
  rw [sameProbe e v,sameProbe e v]

theorem logical (g : Awake t sc u V x) :
    g.X.line.desk.LiveState sc ∧ g.X.line.desk.Oriented :=
  ⟨g.ready.state.present.base.armed.ready.live,g.ready.state.present.base.armed.ready.side⟩

#print axioms logical
#print axioms samePost
end PortEpoch.Later.Selection

