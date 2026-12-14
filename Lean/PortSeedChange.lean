import PortSeedCommit

/-! Clipping one row only changes its own tail cell. The cached
winners and all other persistent trees stay valid at the larger
allocation bound. This lemma also covers register-only changes with
the selected row reinstalled unchanged. -/
namespace PortSeedThreshold
open Lean.Grind PortChart ParityCode PortDeadlineTree
open PortLaneDirectory (Directory replaceAt)
open PortLaneHeaders (Headers)
open PortLaneLayout (Geometry record interval)
open PortLaneRetain (record_separate)
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job)
open PortIndexFootprint (Safe)
open FiveScanIndex (Tree)
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x y : Ctrl F P}
  {d m n base border stop : Nat} {l : HeapLayout d}
  {trees : Route d → Tree Nat Nat} {f : Route d → Nat → Nat}
  {send : Route d → Nat} {mode row : Route d → Bool} {heads : Route d → Option Nat}
  {foot : Nat → Prop} {jobs : Route d → List Job} {r : Route d} {t : Tree Nat Nat}

structure Change (x y : Ctrl F P) (m q : Nat) : Prop where
  keep : ∀ i,128≤i → i<m → i≠q+4 → y.index i=x.index i
  val : ∀ i,100≤i → y.value i=x.value i

theorem Edited.change {k : Nat} (e : Edited x y m k) (eq : x.index 101=record base r) :
    Change x y m (record base r) :=
  ⟨fun _ _ _ g => e.keep _ (by omega) (by rw [eq];exact g),
    fun i h => e.val i (by omega) (by omega) (by omega)⟩

theorem Change.headers (e : Change x y m (record base r)) (grow : m≤n)
    (lo : 128≤border)
    (h : Headers l base border stop m send mode row heads jobs x) :
    Headers l base border stop n send mode row heads jobs y := by
  have hi := h.borderLo
  have top := h.arena
  have before := (interval base r).1
  have endR := h.endLo r
  have eq (q : Route d) (i : Nat) (a : i<6) (b : i≠4) :
      y.index (record base q+i)=x.index (record base q+i) := by
    have side := (interval base q).1
    have endQ := h.endLo q
    apply e.keep _ (by omega) (by omega)
    by_cases c : q=r
    · subst q;omega
    exact record_separate _ c a (by decide)
  refine ⟨h.well,h.before,h.borderHi,h.borderLo,h.arena,
    fun q=>Nat.lt_of_lt_of_le (h.endLo q) grow,
    fun q=>(eq q 0 (by decide) (by decide)).trans (h.leaf q),?_,?_,h.route,
    fun q=>(eq q 2 (by decide) (by decide)).trans (h.source q),h.sHi,
    fun q=>(eq q 5 (by decide) (by decide)).trans (h.flags q),
    fun q=>(eq q 3 (by decide) (by decide)).trans (h.output q)⟩
  · intro q
    rw [eq q 1 (by decide) (by decide)]
    exact PortDeadlineSort.sealed_transport
      (fun i l k=>(e.keep i (by omega) (by omega) (by omega)).symm)
      (h.path q) (h.sealPath q)
  intro q
  rw [eq q 1 (by decide) (by decide)]
  exact h.sealPath q

theorem Change.dir (e : Change x y m (record base r)) (grow : m≤n)
    (lo : 128≤base) (high : ∀ i,foot i → 128≤i)
    (b : Directory l base m trees f foot x)
    (new : Safe foot n (f r) y.index t (y.index (record base r+4))) :
    Directory l base n (replaceAt trees r t) f foot y := by
  refine ⟨b.start,b.heapBefore,fun q=>Nat.lt_of_lt_of_le (b.recordBefore q) grow,?_,b.clean⟩
  intro q
  by_cases z : q=r
  · subst q
    simpa [replaceAt] using! new
  have left := (interval base q).1
  have right := b.recordBefore q
  rw [replaceAt,ite_eq_right z,e.keep _ (by omega) (by omega)
    (record_separate base z (by decide) (by decide))]
  exact (b.cursor q).transport grow
    (fun i _ k a=>e.keep i (high i a) k (((b.clean i a).2 r).2)) (fun _=>id)

theorem Change.layout (e : Change x y m (record base r))
    (low : ∀ i∈l.cells,128≤i)
    (b : Directory l base m trees f foot x) (g : Geometry l base x) :
    Geometry l base y ∧ l.state y=l.state x := by
  have left := (interval base r).1
  have bound := b.recordBefore r
  have same (i) (v : i∈l.cells) :=
    e.keep i (low i v) (by have := b.heapBefore i v;omega)
      (by have := b.heapBefore i v;omega)
  have big := g.high
  have eq := PortLaneAdvance.state_same l same (fun i v=>by
    rcases PortLaneLayout.apart g r i v with z|a|b
    · exact .inl z
    · exact .inr (by omega)
    exact .inr b.1) e.val
  refine ⟨⟨big,?_,by rw [eq];exact g.valid⟩,eq⟩
  intro q
  rw [same _ (l.slot_mem q)]
  exact g.slots q

#print axioms Edited.change
#print axioms Change.headers
#print axioms Change.dir
#print axioms Change.layout

end PortSeedThreshold
