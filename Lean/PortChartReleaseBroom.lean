import PortChartReleaseRelay
import PortChartReleaseOrient

/-! Forget both slot classes before orientation. Both retired
coordinates are actual descriptor loads, not constants in the code. -/
namespace PortEpoch.Physical.Schur
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotCursor (key Stable)
open PortScanArena (lift liftRun Arena limit)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N R d r c k i j : Nat} {s s₁ s₂ : Store F}

open PortRoster (Roster Layout Encoded Slot Shows)
open PortChart.Replay (Untouched)
open StencilPivotBuild (probe firstFee)
open PortGauge.Seek (Window Fixed)
variable {sc:Scalars P} {rr:Roster} {p g:Nat}

def retireRoster (rr:Roster) (d r:Nat) := PortRoster.edit
  (PortRoster.edit rr d (fun _=>.off)) r (fun _=>.off)

def unclass (t:Table) (ix:Nat) :=
  PortRoster.prep t ;;ₚ block [.mov 13 ix] ;;ₚ PortRoster.changeAt (fun _=>.off)

def eraseBoth (t:Table) := unclass t 22 ;;ₚ unclass t 23

structure FixedOff (t:Table) (u:Input F P) (x y:Ctrl F P) : Prop where
  kept : ∀ i, (i<10 ∨ 21<i) → (i<extent t u ∨ extent t u+64*u.n≤i) → y.index i=x.index i
  field : y.field=x.field
  value : y.value=x.value
  result : y.result=x.result

theorem FixedOff.frame (h:FixedOff t u x y) : PortRoster.Frame t u x y :=
  ⟨fun _ a _ b=>h.kept _ a b,h.field,h.value,h.result⟩

theorem FixedOff.reg (h:FixedOff t u x y) (l:22≤i) (b:i≤49) : y.index i=x.index i := by
  have :=PortRoster.bounds t u
  exact h.kept i (by omega) (by omega)

theorem FixedOff.trans (h:FixedOff t u x y) (a:FixedOff t u y z) :
    FixedOff t u x z :=
  ⟨fun _ b d=>(a.kept _ b d).trans (h.kept _ b d),a.field.trans h.field,
    a.value.trans h.value,a.result.trans h.result⟩

theorem unclassRun (sc : Scalars P) (lay : PortRoster.Layout t u x) (v : Encoded t u rr x)
    (ix:Nat) (hi:21<ix) (ptr:x.index ix=p) (lo:p<physical u.n) :
    ∃ y, Runs sc u (unclass t ix) x y (49*physical u.n+41) ∧ FixedOff t u x y ∧
      Encoded t u (PortRoster.edit rr p (fun _=>.off)) y := by
  obtain ⟨w,b,f,a⟩ := PortRoster.prepRun sc lay
  let z := setI w 13 (w.index ix)
  have mov : Runs sc u (block [.mov 13 ix]) w z 1 := straight sc u w _
  have keep : Untouched x z 10 21 :=
    ⟨fun k l=>(set_ne w _ (by omega)).trans (f.same k l),f.field,f.val,f.res⟩
  have ks : PortRoster.Keys z := ⟨a.zero,a.one,a.two,a.three⟩
  have got : z.index 13=p := (f.same ix (.inr hi)).trans ptr
  obtain ⟨l,d,h,post⟩:=PortRoster.changeRun sc (fun _=>.off) (v.scratch keep) ks a.memory got lo
  refine ⟨l,(b.seq (mov.seq d)).mono (by unfold physical at *;omega),⟨?_,
    h.field.trans keep.field,h.val.trans keep.val,h.res.trans keep.res⟩,post⟩
  intro i e f
  unfold physical at lo
  exact (h.same i (by omega) (by omega) (by omega) (by omega)).trans (keep.same i e)

theorem eraseBothRun (sc : Scalars P) (lay : PortRoster.Layout t u x) (v : Encoded t u rr x)
    (row:x.index 22=d) (col:x.index 23=r) (hd:d<physical u.n) (hr:r<physical u.n) :
    ∃ y, Runs sc u (eraseBoth t) x y (98*physical u.n+82) ∧ FixedOff t u x y ∧
      Encoded t u (retireRoster rr d r) y := by
  obtain ⟨m,mv,er,en⟩:=unclassRun sc lay v 22 (by decide) row hd
  obtain ⟨z,zv,fr,zs⟩:=unclassRun sc (er.frame.layout lay) en 23 (by decide)
    ((er.reg (by decide:22≤23) (by decide)).trans col) hr
  exact ⟨z,(mv.seq zv).mono (by omega),er.trans fr,zs⟩

#print axioms FixedOff.frame
#print axioms FixedOff.reg
#print axioms FixedOff.trans
#print axioms unclassRun
#print axioms eraseBothRun
end PortEpoch.Physical.Schur

namespace PortEpoch.Physical.Schur
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotCursor (key Stable)
open PortScanArena (lift liftRun Arena limit)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N R d r c k i j : Nat} {s s₁ s₂ : Store F}

open PortChart.Exit (owns RoundState Station Books Cabinet)
open PortChart.Exit.Sweeper (Match Realized)
open PortOwnership (Rules Owned)
open ForestLine.Executable (Desk Frontline Shelf)
open ParityPrice (Lex)
open RebuildRetire (shorter retired)
open ParityBud (schur)
variable {sc:Scalars P} {X Y : Frontline F P} {w:Books P} {δ : Lex P}

open PortRoster (Roster Slot Shows)
variable {rr:Roster} {A B: Shelf F}

theorem afterShows (roster:Shows N rr false A.rows A.cols)
    (ps:A.Sparse) (row:A.rows.Perm (d::B.rows)) (col:A.cols.Perm (r::B.cols)) :
    Shows N (retireRoster rr d r) false B.rows B.cols := by
  have da:=row.mem_iff.mpr List.mem_cons_self
  have ra:=col.mem_iff.mpr List.mem_cons_self
  have dr:d≠r:=fun e=>Shelf.noCross ps da (e.symm ▸ ra)
  obtain ⟨nd,ne,_⟩:=List.nodup_append.mp ps.1
  have x: d∉B.rows:=(List.nodup_cons.mp (row.nodup_iff.mp nd)).1
  have y: r∉B.cols:=(List.nodup_cons.mp (col.nodup_iff.mp ne)).1
  have z: d∉B.cols:=fun b=>Shelf.noCross ps da (col.mem_iff.mpr (List.mem_cons_of_mem _ b))
  have a: r∉B.rows:=fun b=>Shelf.noCross ps (row.mem_iff.mpr (List.mem_cons_of_mem _ b)) ra
  constructor
  · intro i m
    by_cases m₁:i=d
    · subst i;simp [retireRoster,PortRoster.edit,x,dr,Slot.rows]
    by_cases m₂:i=r
    · subst i;simp [retireRoster,PortRoster.edit,a,Slot.rows]
    simpa [retireRoster,PortRoster.edit,m₁,m₂,List.mem_cons] using
      (roster.rows i m).trans row.mem_iff
  intro i m
  by_cases m₁:i=d
  · subst i;simp [retireRoster,PortRoster.edit,z,dr,Slot.cols]
  by_cases m₂:i=r
  · subst i;simp [retireRoster,PortRoster.edit,y,Slot.cols]
  simpa [retireRoster,PortRoster.edit,m₁,m₂,List.mem_cons] using
    (roster.cols i m).trans col.mem_iff

theorem retiredShows (a:Station sc u X w) (mk:k∈w.cs)
    (roster:Shows N rr false X.desk.shelf.rows X.desk.shelf.cols)
    (yB:Y.desk.shelf.B=X.desk.shelf.B) (yN:Y.desk.shelf.N=X.desk.shelf.N)
    (yD:Y.desk.shelf.D=RebuildRep.D (retired (a.shiftBoard δ) k mk).w)
    (yE:Y.desk.shelf.E=RebuildRep.E (retired (a.shiftBoard δ) k mk).w) :
    Shows N (retireRoster rr (w.link k).1 (w.link k).2) false Y.desk.shelf.rows Y.desk.shelf.cols := by
  obtain ⟨rows,cols⟩:=RebuildRep.order (RebuildRetire.ext (s:=a.board) mk)
  apply afterShows roster a.armed.ready.live.sparse
  · rw [Shelf.rows,Shelf.rows,yB,yD,a.escrow.layout.1]
    exact (rows.append_left _).trans List.perm_middle
  rw [Shelf.cols,Shelf.cols,yN,yE,a.escrow.layout.2]
  exact (cols.append_left _).trans List.perm_middle

#print axioms afterShows
#print axioms retiredShows
end PortEpoch.Physical.Schur
