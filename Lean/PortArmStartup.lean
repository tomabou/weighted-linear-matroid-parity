import PortArmCapture
import PortArmSeed
import PortOuterDebit
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The reservation used by the first scan has no live family attached.
Rebind the same paid idle debit to the true chronological family, without
adding a transaction or assuming any owner records in machine memory. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open PortArm.Donor (Stage Tagged Parcel)
open PortChart.Exit.Sweeper (Complete)
open PortChart.Exit.Sweeper.Evict (roster Trace Stable paired observed)
open PortChart.Exit (Network Books)
open ForestLine.Executable.Desk (Response)
open PortScanArena (location)
open StencilPort (header)
open PortPulseRetire (retired)
variable {ds : List Nat} {post : Store F} {w : Books P} {γ : Nat}

open PortPrefix (size spent diff Extends)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)
open PortDispatchSteps (total)
open PortController (step)
open PortPulseRetire (edge)
variable {reject ret done c deg : Nat} {left right gap tail : Program} {price : Cmd}
open PortPulse (Archive Names waiting book renameAt)
open PortChart.Exit (OpenPhase)
open PortChart.Exit.Sweeper (Clear)
variable {archive : Archive}
open PortArm.Stack (Keep)
open PortArm.Seed (Blank program programRun)
open PortScanArena (Protected)

abbrev SeedFrame (u : Input F P) (R : Nat) (x y : Ctrl F P) :=
  Keep x y 10 27 (mark u.n R) (mark u.n R+9*physical u.n)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq P] in
theorem seedSafe (t : Table) (h : SeedFrame u R x y) : Protected t u R x y := by
  have h₁ := StencilPivotWindow.ceiling t
  have h₂ := location u.n R
  have h₃ := PortScanArena.band u.n R
  refine ⟨?_,fun _ _=>congrFun h.field _,fun _ _ _=>congrFun h.val _,h.res⟩
  intro j a _ b
  exact h.same _ (by omega) (by unfold mark;omega)

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Circuit.keep (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (m : Protected t u R x y)
    (same : ∀ j,mark u.n R≤j→j<mark u.n R+9*physical u.n→y.index j=x.index j) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  have tag : Tags u R y f := by
    intro j l
    exact (same _ (by unfold PortArm.Donor.bank;omega)
      (by unfold PortArm.Donor.bank;omega)).trans (h.tags j l)
  exact ⟨m.prepared h.arena h.prepared,m.session h.arena h.session,m.arena h.arena,
    h.owners.copy (fun _ l b=>same _ l (by unfold PortArm.limit at b;omega)),
    tag,h.complete,h.zero,h.names,h.phase,h.linked⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem firstLink (h : Linked u v PortOuterDebit.record) :
    Linked u v (pending u PortPulse.nil) := by
  have g : PortBirth.Grow PortOuterDebit.record (pending u PortPulse.nil) :=
    ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.zero_le _⟩
  exact unchanged ⟨h,g,rfl⟩ (PortPulse.initial _).pending rfl rfl

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem seedCircuit (pr : Prepared t u d S v s x r q xs PortOuterDebit.record)
    (se : Session t u PortOuterDebit.record sc A rs E q f x xs) (ar : Arena t u R x)
    (complete : Complete f s) (zero : Zero (eval s) xs)
    (names : Names (lines u.m u.n) f PortPulse.nil) (phase : OpenPhase sc u f w)
    (linked : Linked u v PortOuterDebit.record) (blank : Blank q.desk.s f.mark) :
    ∃ y,Runs sc u (PortArm.Seed.program t) x y (466*physical u.n+81) ∧ SeedFrame u R x y ∧
      Circuit t u R d S v s y r q xs PortPulse.nil sc A rs E f w (pending u PortPulse.nil) := by
  obtain ⟨y,e,m,o,tags⟩ := programRun sc pr.loaded.space ar
    pr.resident.buffer.live.factors.dim blank
  have p := seedSafe t m
  have b : Circuit t u R d S v s y r q xs PortPulse.nil sc A rs E f w PortOuterDebit.record :=
    ⟨p.prepared ar pr,p.session ar se,p.arena ar,o,tags,complete,zero,names,phase,linked⟩
  exact ⟨y,e,m,b.rebind (firstLink linked) rfl rfl⟩

#print axioms Circuit.keep
#print axioms firstLink
#print axioms seedCircuit
end PortClip
