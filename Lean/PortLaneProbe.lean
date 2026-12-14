import StencilRawRead
import PortLaneRead

/-! The two labels taken from the persistent lane record are the
queries to the actual rank-buffered stencil, not given field values.
The source's side fixes which endpoint is the matrix row. -/
namespace PortLaneProbe
open Lean.Grind StencilCode StencilIndexState StencilIndexLive
open StencilRankLayout StencilPort
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store)
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

def putPair (forward : Bool) : List Atom :=
  if forward then [.mov 20 22,.mov 21 23] else [.mov 20 23,.mov 21 22]
def program (t : Table) (forward : Bool) : Cmd :=
  block (putPair forward) ;;ₜ StencilRawRead.cmd t

def row (forward : Bool) (x : Tape F) := x.ix (if forward then 22 else 23)
def col (forward : Bool) (x : Tape F) := x.ix (if forward then 23 else 22)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F}
  {x : Tape F} {n D w : Nat} {tab : Table}

theorem copied (forward : Bool) :
    let y := after x (putPair forward)
    y.ix 20=row forward x ∧ y.ix 21=col forward x ∧
    (∀ i, i≠20 → i≠21 → y.ix i=x.ix i) ∧ y.mem=x.mem := by
  cases forward <;>
    simp [putPair,after,StencilCode.act,setI,ParityMachine.put,row,col] <;>
    intro i h k <;> simp [h,k]

theorem run (forward : Bool)
    (idx : Indexed tab n w D x) (live : Live tab s n w x)
    (room : n≤64*w*w) (hi : x.ix 22<n) (hj : x.ix 23<n) :
    ∃ y, Runs (program tab forward) x y (StencilRawRead.cost tab w+2) ∧
      y.mem 1=FiveStore.eval s (row forward x) (col forward x) ∧
      (∀ i, i<7 ∨ i=9 ∨ 22≤i → y.ix i=x.ix i) ∧ (∀ i≥3, y.mem i=x.mem i) ∧
      Live tab s n w y ∧ Indexed tab n w D y := by
  let z := after x (putPair forward)
  obtain ⟨i,j,frame,m⟩ := copied (x:=x) forward
  have keep : Kept tab n x z := by
    refine ⟨?_,?_⟩
    · intro k h
      have := (headroom tab).1
      have := live.free
      have := live.apart
      have := idx.eligible.1
      have := idx.eligible.2.1
      have kt := h
      unfold keptAt at kt
      exact frame k (by omega) (by omega)
    · exact fun k _ => congrFun m k
  have shifted := idx.keep (fun k ok => frame k (by omega) (by omega))
  have rowok : z.ix 20<n := by rw [i];cases forward <;> assumption
  have colok : z.ix 21<n := by rw [j];cases forward <;> assumption
  obtain ⟨y,run,h,still,indices⟩ :=
    StencilRawRead.run shifted (keep.live live) room rowok colok
  refine ⟨y,?_,?_,?_,?_,still,indices⟩
  · have pre : Runs (block (putPair forward)) x z 2 := by
      cases forward <;> exact straight _ _
    exact (pre.seq run).mono (by omega)
  · rw [h.read,i,j]
  · intro k good
    exact (h.fixed k good).trans (frame k (by omega) (by omega))
  · intro k good
    exact (h.stable k good).trans (congrFun m k)

#print axioms run
end PortLaneProbe
