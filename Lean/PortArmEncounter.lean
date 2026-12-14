import PortArmOpen
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The chronological notebook and real pair stock entail the complete
rank/retirement precondition. No caller-supplied arm, queue-head, rank
ticket, credit margin, gate, predecessor register or mask is required. -/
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

abbrev pending (u : Input F P) (b : Archive) := waiting (lines u.m u.n) b.calls
abbrev issued (u : Input F P) (b : Archive) (f : Frontline F P) (i j : Nat) :=
  book (lines u.m u.n) (renameAt (lines u.m u.n) b f.desk (f.desk.indexedFork i j)).calls

structure Encounter (t : Table) (u : Input F P) (R : Nat) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x : Ctrl F P) (r : Roster) (q : Log F P)
    (xs : List Nat) (archive : Archive) (sc : Scalars P) (A : L→Nat→F)
    (rs : List L) (E : List Nat) (f : Frontline F P) (w : Books P) (i j : Nat) : Prop where
  prepared : Prepared t u d S v s x r q xs (pending u archive)
  session : Session t u (pending u archive) sc A rs E q f x xs
  arena : Arena t u R x
  owners : Owners u R x q
  tags : Tags u R x f
  complete : Complete f s
  zero : Zero (eval s) xs
  names : Names (lines u.m u.n) f archive
  phase : OpenPhase sc u f w
  clear : Clear f
  linked : Linked u v (pending u archive)
  winner : (x.index 106,x.index 107)=(i,j)
  hit : f.desk.meet=some (i,j)
  same : f.desk.ancestorAt i=f.desk.ancestorAt j

structure Offered (t : Table) (u : Input F P) (R : Nat) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x : Ctrl F P) (r : Roster) (q : Log F P)
    (k : Nat) (ys : List Nat) (archive : Archive) (sc : Scalars P) (A : L→Nat→F)
    (rs : List L) (E : List Nat) (f : Frontline F P) (w : Books P) (i j : Nat) : Prop where
  collision : Collision t u d S v s x r q k ys (pending u archive)
    (issued u archive f i j) sc A rs E f i j
  arms : ReadyArms u R x q f i j
  net : Network u f.desk f.mark w
  arena : Arena t u R x
  tags : Tags u R x f
  own : PortOwnership.Owned s (Stable f.desk f.mark)
  renew : Renew u v (pending u archive) (issued u archive f i j)
  room : edge (pending u archive)+(released u f i j).length≤edge (issued u archive f i j)
  gate : x.index 25=(site q f i j k).gate

theorem Encounter.openRun (h : Encounter t u R d S v s x r q xs archive sc A rs E f w i j) :
    ∃ k ys y, xs=k::ys ∧ Runs sc u (opening t) x y (openFee u.n) ∧ Safe u R x y ∧
      Offered t u R d S v s y r q k ys archive sc A rs E f w i j := by
  obtain ⟨emit,up,route,amount⟩ := h.names.event h.phase h.clear h.hit h.same
  have legal := h.prepared.loaded.space.legal
  have pos := (PortBill.dimensions legal.1 legal.2).1
  obtain ⟨k,ys,rfl,_,_⟩ := h.prepared.loaded.stock.pop pos emit.after up
  obtain ⟨y,e,b,res⟩ := openingRun h.prepared h.session h.arena h.owners h.winner h.hit h.same
  have p := safeOpening t b
  have m := PortChart.Exit.Sweeper.Evict.arity f.mark
    ((f.desk.indexedFork i j).keys f.desk.s.g.block) (physical u.n)
  exact ⟨k,ys,y,rfl,e,b,⟨p.prepared h.arena h.prepared,p.session h.arena h.session,h.hit,
    h.same,route,emit.after,up,rfl,res.parent,h.zero⟩,res.arms,h.phase.base.escrow.toNetwork,
    p.arena h.arena,safeTags b h.arena h.tags,paired h.complete.2 h.complete.1.2,
    emit.renew h.linked,Nat.le_trans (Nat.add_le_add_left m _) (Nat.le_of_eq amount.symm),res.gate⟩

omit [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Settled.prepend (h : Settled t u R d S v s y z r q k ys z₁ sc A rs E f i j)
    (a : Arena t u R x) (m : Safe u R x y) :
    Settled t u R d S v s x z r q k ys z₁ sc A rs E f i j := by
  have l := (safeOpening t m).strong a.above
  have lo := PortFreshBank.before t u
  refine ⟨h.done,⟨h.frame.arena,Nat.le_trans (Nat.le_of_eq l.1.symm) h.frame.base,?_⟩,h.owners,
    h.tags,h.complete,h.value.trans m.val,h.result.trans m.res⟩
  intro i hi sm outside
  refine (h.frame.fixed _ hi (by rw [l.1];exact sm) outside).trans ?_
  unfold PortFreshBank.top at hi
  exact m.same _ (by omega) (by omega)

#print axioms Encounter.openRun
#print axioms Settled.prepend
end PortClip
