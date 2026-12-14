import BoardFalling
/-!
# The extra half of BT2 is required only in the reserve

A usable reserve is an idle or reversed occupied block. The mark of a
freshly fused block is always minus, so no newly created or just
projected forward block has this obligation.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j k d x y r t b : Nat}

def Books.stalk (w : Books P) (k : Nat) :=
  if w.sets k (w.link k).1 then (w.link k).2 else (w.link k).1

theorem Network.stalk (n : Network u a mark w) (mk : k∈w.cs) :
    w.stalk k ∈ a.shelf.axes ∧ a.s.g.block (w.stalk k) = a.s.g.block (w.link k).1 ∧
    w.sets k (w.stalk k) = false := by
  obtain ⟨l,r⟩ := n.axes mk
  have diff := (n.own _ mk _ mk).mpr rfl
  unfold Books.stalk
  split
  · exact ⟨r,(n.inner _ mk).symm,by grind⟩
  · exact ⟨l,rfl,by grind⟩

variable [Field F]

def Reserve (a : Desk F P) (mark : Nat → Option Nat) (w : Books P) :=
  ∀ k ∈ w.cs, ∀ d, mark (a.s.g.block (w.link k).1) = some d → a.s.g.role d ≠ .minus →
    ∀ i, w.sets k i = true → Touch a.shelf.M (w.stalk k) i → i = w.tip k

theorem Reserve.empty (e : w.cs = []) : Reserve a mark w := by simp [Reserve,e]

variable [IntModule P]
theorem Reserve.ticked (v : Reserve a mark w) (δ : Lex P) :
    Reserve (a.bump δ) mark (w.tick a mark δ) := v

variable [LE P] {sc : Scalars P}

theorem Reserve.rose (v : Reserve a mark w) (h : Network u a mark w) (live : a.LiveState sc)
    (rest : a.Sleeping sc mark s.pool) (quiet : a.Quiet s.pool)
    (hit : a.Discovery x y) :
    Reserve (a.wake (s.pool y) x y) mark w := by
  intro k m d md role
  apply v k m d md
  intro minus
  by_cases same : a.s.g.block (w.link k).1 = a.s.g.block y
  · have old := hit.real live
    obtain ⟨_,_,acts⟩ := rest y old hit.idle
    change mark (a.s.g.block (w.link k).1) = some d at md
    rw [same] at md
    rw [md] at acts
    have idle := quiet _ old hit.idle d (.inl acts.2)
    rw [minus] at idle
    contradiction
  have block : a.s.g.block d ≠ a.s.g.block y :=
    fun eq => same ((h.marks _ _ md).2.1.symm.trans eq)
  exact role (by change (a.s.wake (s.pool y) x y).g.role d = .minus; simp [Book.wake,block,minus])

variable [DecidableEq F] [DecidableLE P]

theorem Station.locked (h : Station sc u s w) (mk : k∈w.cs)
    (pay : w.falling s.desk s.mark k = true)
    (cab : Cabinet s w) (v : Reserve s.desk s.mark w) :
    ParentReady h.board k := by
  have f := h.flag mk pay
  have side := h.escrow.stalk mk
  have eq : bud h.board.w k = w.stalk k := rfl
  rw [eq] at f
  have label := f.1
  rw [side.2.1] at label
  have lock := v k mk _ label (by rw [f.2];decide)
  refine ⟨h.aligned cab,h.sealed cab mk,⟨(cab.kept _ mk).1,?_⟩⟩
  intro i j touch valid
  have cut : i = w.tip k ∨ i = w.stalk k := by
    change i = (w.link k).1 ∨ i = (w.link k).2 at valid
    unfold Books.tip Books.stalk
    split <;> grind only
  rcases cut with rfl|rfl
  · have sharp := h.escrow.tipData mk
    have link := cab.kept.enclosed h.escrow.toNetwork h.armed.ready.live.sparse mk j touch
    have mj := (Shelf.places h.armed.ready.live.sparse
      (show Touch s.desk.shelf.M (w.tip k) j from touch)).2
    by_cases landed : j = w.stalk k
    · right;rw [landed];exact RebuildMove.budSlot h.board.w k
    exact .inl (sharp.2.trans (((h.tagAll mk pay mj).mpr
      ⟨link.symm.trans (((h.tagAll mk pay sharp.1).mp sharp.2).1),landed⟩).symm))
  · cases z : w.sets k j with
    | false => exact .inl (side.2.2.trans z.symm)
    | true =>
      right; rw [lock _ z touch]
      exact RebuildMove.tipSlot h.board.w k

#print axioms Station.locked
#print axioms Reserve.rose
end PortChart.Exit
