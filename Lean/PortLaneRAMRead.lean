import PortLaneProbe
import PortLaneTag

/-! Interpret the stencil reader as a real controller segment with the
same PC, field tape and index tape. Returns the selected field element
without any abstract lookup supplied as input. -/
namespace PortLaneRAMRead
open Lean.Grind PortChart ParityCode ParityMachine ParityRectRun
open StencilRankLayout StencilIndexState
open TensorBlocks (Table)
open FiveStore (Store)
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

def tape (x : Ctrl F P) : RollCode.Tape F := ⟨x.index,x.field⟩

def embed (c : StencilCode.Cmd) : Cmd :=
  ⟨StencilCode.size c,StencilCode.emit c,StencilCode.length c⟩

def orient (t : Table) : Cmd :=
  block [.lit 19 0] ;;ₚ fork (.le 89 19)
    (embed (PortLaneProbe.program t false)) (embed (PortLaneProbe.program t true))

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P} {s : Store F} {N w D : Nat} {tab : Table}

theorem lift {y : RollCode.Tape F} {c : StencilCode.Cmd} {n : Nat}
    (r : StencilCode.Runs c (tape x) y n) :
    Runs sc u (embed c) x (RollCode.pack x y x.pc) n := by
  intro front back
  obtain ⟨j,tr,cost⟩ := StencilCode.bounded (sc:=sc) (u:=u) r x front back
  exact ⟨j,cost,tr⟩

theorem read (row : Bool) (indexed : Indexed tab N w D (tape x)) (live : Live tab s N w (tape x))
    (room : N≤64*w*w) (a : x.index 22<N) (b : x.index 23<N) :
    ∃ y, Runs sc u (embed (PortLaneProbe.program tab row)) x y (StencilRawRead.cost tab w+2) ∧
      y.field 1=FiveStore.eval s (PortLaneProbe.row row (tape x)) (PortLaneProbe.col row (tape x)) ∧
      (∀ i, i<7 ∨ i=9 ∨ 22≤i → y.index i=x.index i) ∧ (∀ i≥3, y.field i=x.field i) ∧
      y.value=x.value ∧ y.result=x.result ∧ Live tab s N w (tape y) ∧ Indexed tab N w D (tape y) := by
  obtain ⟨z,trace,hit,fix,keep,ready,mapped⟩ := PortLaneProbe.run row indexed live room a b
  exact ⟨RollCode.pack x z x.pc,lift (sc:=sc) (u:=u) trace,hit,fix,keep,rfl,rfl,ready,mapped⟩

theorem query (row : Bool) (direction : x.index 89=row.toNat)
    (indexed : Indexed tab N w D (tape x)) (live : Live tab s N w (tape x))
    (room : N≤64*w*w) (a : x.index 22<N) (b : x.index 23<N) :
    ∃ y, Runs sc u (orient tab) x y (StencilRawRead.cost tab w+5) ∧
      y.field 1=FiveStore.eval s (PortLaneProbe.row row (tape x)) (PortLaneProbe.col row (tape x)) ∧
      (∀ i, i≠19 → i<7 ∨ i=9 ∨ 22≤i → y.index i=x.index i) ∧
      (∀ i≥3, y.field i=x.field i) ∧ y.value=x.value ∧ y.result=x.result ∧
      Live tab s N w (tape y) ∧ Indexed tab N w D (tape y) := by
  let q := setI x 19 0
  have lead : Runs sc u (block [.lit 19 0]) x q 1 := straight _ _ _ _
  have preserve i (ne : i≠19) : q.index i=x.index i := by simp [q,setI,put,ne]
  have idx : Indexed tab N w D (tape q) :=
    indexed.keep (fun i h => preserve i (by omega))
  have up : StencilIndexLive.Kept tab N (tape x) (tape q) := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro i h
    have bound := (StencilPort.headroom tab).1
    have hfree := live.free
    have hsp := live.apart
    have hi := indexed.eligible.1
    have hj := indexed.eligible.2.1
    unfold StencilIndexLive.keptAt at h
    simp only [tape] at h hfree hsp hi hj
    exact preserve i (by omega)
  have qrow : q.index 22=x.index 22 := preserve 22 (by decide)
  have qcol : q.index 23=x.index 23 := preserve 23 (by decide)
  have tag : q.index 89=row.toNat := (preserve 89 (by decide)).trans direction
  have zero : q.index 19=0 := rfl
  obtain ⟨y,h,v,high,mem,weights,res,stay,layout⟩ :=
    read (sc:=sc) (u:=u) (x:=q) row idx (up.live live) room (qrow.symm ▸ a) (qcol.symm ▸ b)
  refine ⟨y,?_,?_,(fun i ne ok => (high i ok).trans (preserve i ne)),mem,weights,res,stay,layout⟩
  · unfold orient
    cases row
    · have yes : test q (.le 89 19) := by simp [test,tag,zero]
      exact (lead.seq (Runs.yes yes h (embed (PortLaneProbe.program tab true)))).mono (by omega)
    · have no : ¬test q (.le 89 19) := by simp [test,tag,zero]
      exact (lead.seq (Runs.no no h (embed (PortLaneProbe.program tab false)))).mono (by omega)
  · cases row <;> simpa [PortLaneProbe.row,PortLaneProbe.col,tape,qrow,qcol] using v

#print axioms query
end PortLaneRAMRead
