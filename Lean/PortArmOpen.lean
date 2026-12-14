import PortArmDraw
import PortArmPC
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The winning probe's actual ordered snapshot occupies ix106, ix107.
Read it only once, before using any query/reset/clip scratch. -/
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

open PortArm.Stack (draw drawRun Keep Result)
open PortScanArena (Protected)
open PortArm (address addressRun room)

def opening (t : Table) := block [.mov 30 106,.mov 31 107] ;;ₚ address t ;;ₚ draw
def openFee (n : Nat) := 597*physical n+137

abbrev Safe (u : Input F P) (R : Nat) (x y : Ctrl F P) :=
  Keep x y 10 36 (mark u.n R) (mark u.n R+8*physical u.n)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem safeOpening (t : Table) (h : Safe u R x y) : Protected t u R x y := by
  have h₁ := StencilPivotWindow.ceiling t
  have h₂ := location u.n R
  have h₃ := PortScanArena.band u.n R
  refine ⟨?_,fun _ _=>congrFun h.field _,fun _ _ _=>congrFun h.val _,h.res⟩
  intro j a _ b
  exact h.same _ (by omega) (by unfold mark;omega)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem safeTags (h : Safe u R x y) (a : Arena t u R x) (tags : Tags u R x f) :
    Tags u R y f := by
  have hi := (room a).2.1
  exact fun _ dk=>(h.same _ (by unfold PortArm.Donor.bank mark;omega)
    (by unfold PortArm.Donor.bank;omega)).trans (tags _ dk)

theorem openingRun (start : Prepared t u d S v s x r q (k::ys) z₀)
    (sess : Session t u z₀ sc A rs E q f x (k::ys)) (ar : Arena t u R x) (o : Owners u R x q)
    (win : (x.index 106,x.index 107)=(i,j)) (hit : f.desk.meet=some (i,j))
    (same : f.desk.ancestorAt i=f.desk.ancestorAt j) :
    ∃ y, Runs sc u (opening t) x y (openFee u.n) ∧ Safe u R x y ∧
      Result (mark u.n R) (physical u.n) y q.desk.s (f.desk.indexedFork i j) := by
  let m := setI (setI x 30 (x.index 106)) 31 (x.index 107)
  have e : Runs sc u (block [.mov 30 106,.mov 31 107]) x m 2 := straight sc u x _
  have p : Safe u R x m :=
    ⟨fun _ a _=>(set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)),rfl,rfl,rfl⟩
  have pr := safeOpening t p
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
  obtain ⟨y,w,h,res⟩ := drawRun u sess.armed.ready.live hit same high lo ptr next.dim dir v₁ v₂
  have move : Safe u R m b := ⟨fun _ h _=>frame.keep _ (by omega),frame.field,frame.val,frame.res⟩
  rw [show f.desk.s=q.desk.s by rw [sess.desk]] at res
  exact ⟨y,(e.seq (read.seq w)).mono (by unfold openFee;omega),(p.trans move).trans h,res⟩

#print axioms openingRun
end PortClip
