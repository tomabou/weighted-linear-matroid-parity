import PortArmAwake
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A same-price wake uses the same schedule, stock, physical chart
and descriptor ownership. Only the current notebook event changes. -/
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
open PortPulse (wakeAt)
open PortScanArena (Protected)

abbrev noted (u : Input F P) (b : Archive) := book (lines u.m u.n) b.calls

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem unchanged (h : Renew u v z₀ z₁) (valid : PortLedger.Valid (lines u.m u.n) z₁)
    (actual : demand z₁=demand z₀) (same : z₁.start=z₀.start) : Linked u v z₁ := by
  have grow : PortLedger.created z₀≤PortLedger.created z₁ := by
    have := h.sameParent
    unfold demand at actual
    omega
  obtain ⟨b,eq⟩ := h.linked
  subst z₀
  exact ⟨PortBirth.rebind b valid same grow h.grow,rfl⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Circuit.rebind
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (link : Linked u v z₁) (same : z₁.start=z₀.start) (paid : demand z₁=demand z₀) :
    Circuit t u R d S v s x r q xs archive sc A rs E f w z₁ := by
  have a := h.prepared.loaded
  have ready : Loaded t u z₁ q x xs :=
    ⟨a.space,a.stored,a.stock.toReady,by rw [paid];exact a.stock.account⟩
  have g : Meter (lines u.m u.n) (PortLedger.cuts z₁.start).length q xs := by
    rw [same];exact h.prepared.meter
  exact ⟨⟨h.prepared.resident,ready,g,h.prepared.matrix⟩,
    ⟨h.session.desk,h.session.armed,ready,g,h.session.cover,h.session.reverse⟩,h.arena,h.owners,
    h.tags,h.complete,h.zero,h.names,h.phase,link⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Circuit.stays
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (m : Protected t u R x y) (kept : PortScanArena.Stays u.n R x y) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  have tag : Tags u R y f := by
    intro j l
    exact (kept _ (by unfold PortArm.Donor.bank;omega)
      (by unfold PortArm.Donor.bank mark PortScanArena.dynamic;omega)).trans (h.tags j l)
  exact ⟨m.prepared h.arena h.prepared,m.session h.arena h.session,m.arena h.arena,
    h.owners.stays kept,tag,h.complete,h.zero,h.names,h.phase,h.linked⟩

theorem Circuit.shift {δ : ParityPrice.Lex P}
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (closed : ParityGuard.Closed f.desk.s.g f.desk.shelf.M)
    (timed : f.desk.timed (w.cap f.desk f.mark) sc=some δ) (pos : 0<δ) :
    Circuit t u R d S v s x r (q.tick δ) xs archive sc A rs E (f.shift δ)
      (w.tick f.desk f.mark δ) z₀ := by
  have ph := h.phase.keep (.move h.phase.base closed timed pos)
  have a := h.session.tick δ ph.base.armed.ready.live
  exact ⟨⟨h.prepared.resident,a.ready,a.meter,h.prepared.matrix⟩,
    a,h.arena,⟨h.owners.slots,h.owners.links.prev,h.owners.links.gate,h.owners.links.name⟩,h.tags,h.complete,h.zero,h.names,ph,h.linked⟩

theorem Circuit.wake
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w (pending u archive))
    (cl : Clear f) (win : (x.index 106,x.index 107)=(i,j))
    (no : f.desk.meet=none) (disc : f.desk.discover=some (i,j)) :
    let b := wakeAt archive f.desk j
    let a := f.rising i j
    let q' := q.wake (f.pool j) i j
    ∃ y,Runs sc u (awakening t) x y (wakeFee u.n) ∧ Safe u R x y ∧
      Circuit t u R d S v s y r q' xs b sc A rs E a w (noted u b) ∧
      History sc q q' ∧ a.desk.stock < f.desk.stock ∧ Clear a := by
  intro b a q'
  have next : f.next=some a := by simp [Frontline.next,no,disc,a]
  have move := h.phase.keep (.zero h.phase.base next)
  have e : w.next f=w := by simp [PortChart.Exit.Books.next,no]
  rw [e] at move
  obtain ⟨names,charge⟩ := h.names.progress h.phase cl next
  rw [PortPulse.receipt,no,disc] at names charge
  have same : demand (noted u b)=demand (pending u archive) := by
    have d := charge.due
    rw [no] at d
    exact d
  have link := unchanged (charge.renew h.linked) charge.after same rfl
  obtain ⟨y,run,m,owners⟩ := awakeningRun h.prepared h.session h.arena h.owners win disc
  have p := safeOpening t m
  have z := p.prepared h.arena h.prepared
  obtain ⟨path,step,a'⟩ := (p.session h.arena h.session).rise no disc
  have before : Circuit t u R d S v s y r q' xs b sc A rs E a w (pending u archive) :=
    ⟨⟨z.resident,a'.ready,a'.meter,z.matrix⟩,a',p.arena h.arena,owners,safeTags m h.arena h.tags,
      h.complete,h.zero,names,move,h.linked⟩
  obtain ⟨_,_,idle,_,hit⟩ := h.session.armed.ready.live.discovered disc
  have atJ := (Shelf.places h.session.armed.ready.live.sparse hit).2
  exact ⟨y,run,m,before.rebind link rfl same,path,step,cl.wake h.phase atJ idle i⟩

#print axioms Circuit.stays
#print axioms Circuit.shift
#print axioms Circuit.wake
end PortClip
