import PortArmLive
import PortArmWake
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Wake a dormant block by following its stored owner pointer. The
frame excludes the entire sender/receiver bank and the two route
journals, and discharges every runtime argument from the snapshot. -/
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
open PortArm.Stack (Keep wakeRun)
open PortArm (address addressRun room)
open PortPulse (wakeAt)

def awakening (t : Table) := block [.mov 30 106,.mov 31 107] ;;ₚ address t ;;ₚ PortArm.Stack.wake
def wakeFee (n : Nat) := 434*physical n+81

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem awakeningRun (start : Prepared t u d S v s x r q xs z₀)
    (sess : Session t u z₀ sc A rs E q f x xs) (ar : Arena t u R x) (o : Owners u R x q)
    (win : (x.index 106,x.index 107)=(i,j)) (disc : f.desk.discover=some (i,j)) :
    ∃ y, Runs sc u (awakening t) x y (wakeFee u.n) ∧ Safe u R x y ∧
      Owners u R y (q.wake (f.pool j) i j) := by
  let m := setI (setI x 30 (x.index 106)) 31 (x.index 107)
  have e : Runs sc u (block [.mov 30 106,.mov 31 107]) x m 2 := straight sc u x _
  have p : Safe u R x m :=
    ⟨fun _ a _=>(set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)),rfl,rfl,rfl⟩
  have pr := safeOpening t p
  have st := pr.prepared ar start
  obtain ⟨b,read,frame,next⟩ := addressRun sc st.loaded.space (pr.arena ar)
    st.resident.buffer.live.factors.dim
  have lo : 36<mark u.n R := by have := (room ar).2.1;unfold mark;omega
  have dir : Directory (mark u.n R) (physical u.n) b q.desk.s := by
    refine o.copy ?_
    intro l lb _
    exact (frame.keep _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))
  have high := start.loaded.stock.high
  rw [sess.desk] at high
  have v₁ : b.index 30=i := (frame.keep _ (by decide)).trans
    ((set_ne _ _ (by decide)).trans ((set_eq _ _ _).trans (congrArg Prod.fst win)))
  have v₂ : b.index 31=j := (frame.keep _ (by decide)).trans
    ((set_eq _ _ _).trans (congrArg Prod.snd win))
  have ptr := next.ptr
  simp only [PortArm.slot,Nat.mul_zero,Nat.add_zero] at ptr
  obtain ⟨_,_,_,_,edge⟩ := sess.armed.ready.live.discovered disc
  obtain ⟨l,h⟩ := Shelf.places sess.armed.ready.live.sparse edge
  obtain ⟨y,w,g,res⟩ := wakeRun sc u lo dir v₁ v₂ (high _ l) (high _ h) ptr (f.pool j)
  have move : Safe u R m b := ⟨fun _ h _=>frame.keep _ (by omega),frame.field,frame.val,frame.res⟩
  exact ⟨y,(e.seq (read.seq w)).mono (by unfold wakeFee;omega),
    (p.trans move).trans (g.span (by decide) (by decide) (by omega) (by unfold PortArm.limit;omega)),res⟩

/-- One common state, factored so it can be kept through scans and retagged
when a pending invoice is consumed at equal (wake) or larger (fold) demand. -/
structure Circuit (t : Table) (u : Input F P) (R : Nat) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x : Ctrl F P) (r : Roster) (q : Log F P)
    (xs : List Nat) (archive : Archive) (sc : Scalars P) (A : L→Nat→F)
    (rs : List L) (E : List Nat) (f : Frontline F P) (w : Books P) (rec : Record) : Prop where
  prepared : Prepared t u d S v s x r q xs rec
  session : Session t u rec sc A rs E q f x xs
  arena : Arena t u R x
  owners : Owners u R x q
  tags : Tags u R x f
  complete : Complete f s
  zero : Zero (eval s) xs
  names : Names (lines u.m u.n) f archive
  phase : OpenPhase sc u f w
  linked : Linked u v rec

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Circuit.encounter (h : Circuit t u R d S v s x r q xs archive sc A rs E f w (pending u archive))
    (clear : Clear f) (win : (x.index 106,x.index 107)=(i,j)) (hit : f.desk.meet=some (i,j))
    (same : f.desk.ancestorAt i=f.desk.ancestorAt j) :
    Encounter t u R d S v s x r q xs archive sc A rs E f w i j :=
  ⟨h.prepared,h.session,h.arena,h.owners,h.tags,h.complete,h.zero,h.names,h.phase,clear,h.linked,
    win,hit,same⟩

theorem Pressed.live (h : Pressed t u R d S v s x y r q k ys archive sc A rs E f w i j) :
    Circuit t u R d S v s y (painted q f i j k r) (step q f i j k) ys
      (renameAt (lines u.m u.n) archive f.desk (f.desk.indexedFork i j)) sc A rs E
      (f.fuseAt i j (2*k) (2*k+1)) (w.fuse f i j (2*k) (2*k+1)) (issued u archive f i j) := by
  obtain ⟨out,link,ph,n⟩ := h
  obtain ⟨_,a⟩ := out.done
  exact ⟨a.prepared,a.session,out.frame.arena,out.owners,out.tags,out.complete,a.zero,n,ph,link⟩

#print axioms awakeningRun
#print axioms Pressed.live
end PortClip
