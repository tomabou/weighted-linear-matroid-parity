import BoardDropGate
/-!
All surviving tips have exactly frozen rows and columns in a cap
release: neither of the two removed coordinates can be adjacent
to a different tip. This conclusion does not require bud isolation.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildChildren BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
variable {δ : Lex P} {x y : Nat} 
include h

include mk pay
variable (cab : Cabinet s w) (mj : j∈w.cs.erase k)
include cab mj

theorem spareTip {x : Nat} (old : Touch s.desk.shelf.M (w.tip j) x) :
    ¬ RebuildGeometry.slot h.board.w k x := by
  obtain ⟨diff,keep⟩ := h.escrow.unique.mem_erase_iff.mp mj
  intro xk
  have blank := (h.escrow.marks _ _ (h.flag mk pay).1).2.2 j keep
  have outside : w.sets j x=false :=
    (RebuildLimbs.sameSide (w:=h.board.w) keep mk diff xk (RebuildMove.budSlot _ _)).trans blank
  have eq := h.tipWall cab keep old outside
  change x = bud h.board.w j at eq
  exact RebuildGateGeometry.notOwn (w:=h.board.w) mk keep diff
    (RebuildMove.budSlot h.board.w _) (eq ▸ xk)

theorem within {x : Nat} (old : Touch s.desk.shelf.M (w.tip j) x) :
    x ∈ (retired h.board k mk).w.panel := by
  have axis := h.rowOrder.mem_iff.mp (Shelf.places h.armed.ready.live.sparse old).2
  have away := h.spareTip mk pay cab mj old
  exact clean (RebuildRetire.ext mk) axis (fun e=>away (.inl e)) (fun e=>away (.inr e))

theorem frozenAfter : Frozen s.desk.shelf.M (retired h.board k mk).M (w.tip j) := by
  let z := retired h.board k mk
  have live : w.tip j∈z.w.panel :=
    List.mem_append_right _ (slotEnd (w:=z.w) mj (RebuildMove.tipSlot _ _))
  intro x
  by_cases m : x∈z.w.panel
  · have neg1 : schur h.board.M (R h.board k) (C h.board k) (w.tip j) x = h.board.M (w.tip j) x := by
      apply Classical.byContradiction
      intro ne
      exact h.spareTip mk pay cab mj (x:=C h.board k) (.inl (RebuildGraftDual.changed ne).1) (.inr rfl)
    have neg2 : schur h.board.M (R h.board k) (C h.board k) x (w.tip j) = h.board.M x (w.tip j) := by
      apply Classical.byContradiction
      intro ne
      exact h.spareTip mk pay cab mj (x:=R h.board k) (.inr (RebuildGraftDual.changed ne).2) (.inl rfl)
    exact ⟨(ite_eq_left (show w.tip j∈shorter h.board.w k ∧ x∈shorter h.board.w k
        from ⟨live,m⟩)).trans neg1,
      (ite_eq_left (show x∈shorter h.board.w k ∧ w.tip j∈shorter h.board.w k
        from ⟨m,live⟩)).trans neg2⟩
  have old1 : s.desk.shelf.M (w.tip j) x = 0 :=
    Classical.byContradiction (fun e=>m (h.within mk pay cab mj (.inl e)))
  have old2 : s.desk.shelf.M x (w.tip j) = 0 :=
    Classical.byContradiction (fun e=>m (h.within mk pay cab mj (.inr e)))
  have new1 : z.M (w.tip j) x = 0 :=
    Classical.byContradiction (fun e=>m ((supported (s:=h.board) mk _ _ e).2))
  have new2 : z.M x (w.tip j) = 0 :=
    Classical.byContradiction (fun e=>m ((supported (s:=h.board) mk _ _ e).1))
  exact ⟨new1.trans old1.symm,new2.trans old2.symm⟩

theorem sealedAfter :
    SealedAt (retired h.board k mk).M (w.sets j) (w.link j) :=
  SealedAt.frozen (cab.kept _ (List.mem_of_mem_erase mj)) (h.frozenAfter mk pay cab mj)

#print axioms frozenAfter
#print axioms sealedAfter
end PortChart.Exit.Station
