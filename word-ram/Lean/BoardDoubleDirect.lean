import BoardDouble
/-! A projection at any marked bud preserves every interior half-gate.
The donor's only contact in its own block is its tip, and this can
never hit another bud or the proper interior of the contacted cut. -/
namespace PortChart.Exit.Double
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable ParityProjection BoardCalendar
open ForestLine (Touch)
open ForestLine.Executable.Desk (Response)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j k d x y r t b : Nat} {c : Cutout}
  {sc : Scalars P}

variable [DecidableEq F] [DecidableLE P] (v : Double s.desk.shelf w)
  (h : Station sc u s w)
include v h
local notation "A" => s.desk.s
theorem onlyTop (md : s.mark ((A).g.block y) = some d) :
    ∃ j∈w.cs,d=w.stalk j ∧
      ∀x,(A).g.block x=(A).g.block y → Touch s.desk.shelf.M d x → x=w.tip j := by
  obtain ⟨j,m,flag,cover⟩ := h.ports.top _ _ md
  have clear := (h.escrow.marks _ _ md).2.2 _ m
  have split := (h.escrow.own _ m _ m).mpr rfl
  have eq : d=w.stalk j := by
    unfold Books.stalk
    split <;> grind
  refine ⟨j,m,eq,?_⟩
  intro x same hit
  have sp := h.armed.ready.live.sparse
  have distinct : x≠d := by
    intro alias
    subst x
    obtain ⟨l,r⟩ := sp.2 d d (hit.elim id id)
    exact Shelf.noCross sp l r
  have on := (cover _ (Shelf.places sp hit).2).mpr ⟨same,distinct⟩
  exact v j m x on (eq ▸ hit)

theorem silent (md : s.mark ((A).g.block (w.link k).1) = some d)
    (mk : k∈w.cs) (on : w.sets k i=true) (different : i≠w.tip k) :
    ¬Touch s.desk.shelf.M d i ∧ ¬Touch s.desk.shelf.M d (w.stalk k) := by
  obtain ⟨j,m,eq,tip⟩ := v.onlyTop h md
  constructor
  · intro hit
    have id := tip _ (h.escrow.atKey mk on).symm hit
    have yes : w.sets k (w.tip j)=true := id ▸ on
    have blank := (h.escrow.marks _ _ md).2.2 _ mk
    have off : w.sets k (w.stalk j)=false := eq ▸ blank
    have ne : k≠j := fun e=>different (e.symm ▸ id)
    have side := h.escrow.own k mk j m
    unfold Books.stalk at off
    unfold Books.tip at yes
    split at yes <;> grind
  intro hit
  have bad := tip _ (h.escrow.stalk mk).2.1 hit
  by_cases same : k=j
  · subst j
    exact Bool.false_ne_true ((h.escrow.stalk mk).2.2.symm.trans
      (bad.symm ▸ (h.escrow.tipData mk).2))
  have count := h.escrow.unique.mem_erase_iff.mpr ⟨same,mk⟩
  exact (h.oldGate m count).2.1 bad

theorem changed {op : Op Nat} (md : s.mark ((A).g.block op.y) = some op.d)
    (mk : k∈w.cs) (on : w.sets k i=true)
    (hit : Touch (perform s.desk.shelf.M op) (w.stalk k) i) : i=w.tip k := by
  apply Classical.byContradiction
  intro different
  have neither : ¬Touch s.desk.shelf.M (w.stalk k) i :=
    fun nz=>different (v k mk i on nz)
  have a : w.stalk k=op.y → ¬Touch s.desk.shelf.M op.d i := by
    intro e
    have p := ((h.escrow.stalk mk).2.1.symm.trans (congrArg (A).g.block e))
    exact (v.silent h ((congrArg s.mark p).trans md) mk on different).1
  have b : i=op.y → ¬Touch s.desk.shelf.M op.d (w.stalk k) := by
    intro e
    have p := ((h.escrow.atKey mk on).trans (congrArg (A).g.block e))
    exact (v.silent h ((congrArg s.mark p).trans md) mk on different).2
  rcases hit with x|x
  · have diff : perform s.desk.shelf.M op (w.stalk k) i≠s.desk.shelf.M (w.stalk k) i :=
      fun ex=>neither (.inl (ex ▸ x))
    exact (ForestLine.CutShear.shifted diff).elim
      (fun z=>b z.1 (.inr z.2)) (fun z=>a z.1 (.inl z.2))
  have diff : perform s.desk.shelf.M op i (w.stalk k)≠s.desk.shelf.M i (w.stalk k) :=
    fun ex=>neither (.inr (ex ▸ x))
  exact (ForestLine.CutShear.shifted diff).elim
    (fun z=>a z.1 (.inr z.2)) (fun z=>b z.1 (.inl z.2))

theorem scrub (md : s.mark ((A).g.block i)=some ((A).entry i)) :
    Double (s.desk.scrub i r).shelf w :=
  fun _ m _ on a=>v.changed h (op:=s.desk.clearOp i r) md m on a

theorem swing (md : s.mark ((A).g.block i)=some i) (turn : (A).Turning sc i r) :
    Double (s.desk.swing i r).shelf w := by
  have label : s.mark ((A).g.block ((A).entry i))=some i := by rw [turn.marked.2];exact md
  exact fun _ m _ on a=>v.changed h (op:=s.desk.operation i r) label m on a

#print axioms scrub
#print axioms swing
end PortChart.Exit.Double
