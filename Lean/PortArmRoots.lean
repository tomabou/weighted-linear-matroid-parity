import PortArmCompare
import PortArmStartup
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A physical meet is classified before allocating a clip or using any
growth ticket. Only the two temporary stack ranges are overwritten. -/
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
open PortArm.Stack (checkRoots checkRun Keep Cursor rootPair)
open PortArm (address addressRun room limit)

def roots (t : Table) := block [.mov 30 106,.mov 31 107] ;;ₚ address t ;;ₚ checkRoots
def rootsFee (n : Nat) := 470*physical n+103

abbrev StackFrame (u : Input F P) (R : Nat) (x y : Ctrl F P) :=
  Keep x y 10 36 (limit (mark u.n R) (physical u.n)) (mark u.n R+8*physical u.n)

structure Tested (t : Table) (u : Input F P) (R : Nat) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x y : Ctrl F P) (r : Roster) (q : Log F P)
    (xs : List Nat) (archive : Archive) (sc : Scalars P) (A : L→Nat→F)
    (rs : List L) (E : List Nat) (f : Frontline F P) (w : Books P) (rec : Record)
    (i j : Nat) : Prop where
  frame : StackFrame u R x y
  circuit : Circuit t u R d S v s y r q xs archive sc A rs E f w rec
  pair : (y.index 106,y.index 107)=(i,j)
  cursor : Cursor (mark u.n R) (physical u.n) y (rootPair f.desk i j)
  flag : y.index 18=(if f.desk.ancestorAt i=f.desk.ancestorAt j then 1 else 0)

theorem Circuit.testRoots (c : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (win : (x.index 106,x.index 107)=(i,j)) (hit : f.desk.meet=some (i,j)) :
    ∃ y,Runs sc u (roots t) x y (rootsFee u.n) ∧
      Tested t u R d S v s x y r q xs archive sc A rs E f w z₀ i j := by
  have start := c.prepared
  have sess := c.session
  have ar := c.arena
  have o := c.owners
  let m := setI (setI x 30 (x.index 106)) 31 (x.index 107)
  have e : Runs sc u (block [.mov 30 106,.mov 31 107]) x m 2 := straight sc u x _
  have p : StackFrame u R x m :=
    ⟨fun _ a _=>(set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)),rfl,rfl,rfl⟩
  have mask₀ : Safe u R x m := p.span (by decide) (by decide) (Nat.le_add_right _ _) (Nat.le_refl _)
  have pr := safeOpening t mask₀
  have st := pr.prepared ar start
  obtain ⟨b,read,frame,next⟩ := addressRun sc st.loaded.space (pr.arena ar)
    st.resident.buffer.live.factors.dim
  have lo : 36<mark u.n R := by have := (room ar).2.1;unfold mark;omega
  have dir : Directory (mark u.n R) (physical u.n) b f.desk.s := by
    rw [←sess.desk]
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

  obtain ⟨y,walk,h,res,flag⟩ := checkRun u sess.armed.ready.live hit high lo ptr next.dim dir v₁ v₂
  have move : StackFrame u R m b := ⟨fun _ h _=>frame.keep _ (by omega),frame.field,frame.val,frame.res⟩
  have mask : StackFrame u R x y :=
    (p.trans move).trans h
  have full : Safe u R x y := mask.span (by decide) (by decide) (Nat.le_add_right _ _) (Nat.le_refl _)
  have k := safeOpening t full
  have val : Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ :=
    ⟨k.prepared ar start,k.session ar sess,k.arena ar,
      mask.directory lo (Nat.le_refl _) o,safeTags full ar c.tags,c.complete,c.zero,c.names,c.phase,c.linked⟩
  have large : 107<mark u.n R := by
    have hn : 0<physical u.n := Nat.lt_of_lt_of_le start.resident.buffer.live.positive start.resident.buffer.live.narrow
    unfold mark;omega
  refine ⟨y,(e.seq (read.seq walk)).mono (by unfold rootsFee;omega),mask,val,?_,res,flag⟩
  rw [full.same _ (by decide) (by omega),full.same _ (by decide) (by omega)]
  exact win

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Tested.relocate (h : Tested t u R d S v s x y r q xs archive sc A rs E f w z₀ i j)
    (pc : Nat) : Tested t u R d S v s x (jump y pc) r q xs archive sc A rs E f w z₀ i j := by
  have low : 36<mark u.n R := by have := (room h.circuit.arena).2.1; unfold mark;omega
  exact ⟨⟨h.frame.same,h.frame.field,h.frame.val,h.frame.res⟩,
    h.circuit.keep ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩ (fun _ _ _=>rfl),
    h.pair,h.cursor.move low ⟨fun _ _=>rfl,rfl,rfl,rfl⟩,h.flag⟩

#print axioms Circuit.testRoots
#print axioms Tested.relocate
end PortClip
