import BoardPositionDrop
/-! Both halves of each protected gate force a changed Schur entry
to cross the retiring top cut. In particular no internal table of a
surviving gate changes, even for children visited by the relay. -/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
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
open PortController
variable {δ : Lex P} 
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

open Reopen.Gauge (Settled ancestorPay start place exposed)
open Reopen (H cabin headKey)
open ParityShieldPort (depth)
open ForestChain
open ForestLine (coeff)
variable {z x : Nat}

open Reopen.Gauge (Positioned PositionedAll PositionFrame Docket)
open Reopen.Gauge.Heritage (Child)
open Reopen.Gauge.Spine (depths)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {a0 : ForestLine.Executable.Shelf F}

open ParityBRUnique (holes)
open ParityGuard (Outside)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {i' j' : Nat} {new : Frontline F P} {storage : Nat→Nat→List Nat}
  (cab : Cabinet s w) (both : Double s.desk.shelf w)
  (zero : w.q k=0)
  (matrix : new.desk.shelf.M=(retired h.board k mk).M)
  (net : Network u new.desk new.mark (forgetKey w k))
local notation "Rest" => (forgetKey w k)
local notation "N" => (Books.wires (forgetKey w k) new.desk)


include h mk pay cab both

theorem coreFrozen (mj : j∈w.cs.erase k) (aa : w.sets j i=true)
    (bb : w.sets j x=true) : (retired h.board k mk).M i x=s.desk.shelf.M i x := by
  have old := List.mem_of_mem_erase mj
  have ai := h.escrow.loc.scope _ old _ aa
  have ax := h.escrow.loc.scope _ old _ bb
  have noI := h.oldMark mk pay mj aa
  have noX := h.oldMark mk pay mj bb
  have same : h.board.w.S k i=h.board.w.S k x := by
    have eq := h.escrow.loc.block j old _ _ aa bb
    change w.sets k i=w.sets k x
    have nd : i≠D := fun e=>noI (e.symm ▸ RebuildMove.budSlot _ _)
    have nx : x≠D := fun e=>noX (e.symm ▸ RebuildMove.budSlot _ _)
    rw [Bool.eq_iff_iff,h.tagAll mk pay ai,h.tagAll mk pay ax,eq]
    exact and_congr_right' (iff_of_true nd nx)
  apply Classical.byContradiction
  intro diff
  have touched := (RebuildGateMove.dropEffect (s:=h.board) mk (h.gateBoth cab both mk)
    (h.survives mk ai noI) (h.survives mk ax noX) diff).1
  rcases touched with a|a
  · exact Bool.false_ne_true ((a.1.resolve_right noI).symm.trans
      (same.trans (a.2.1.resolve_right noX)))
  exact Bool.false_ne_true ((a.1.resolve_right noX).symm.trans
    (same.symm.trans (a.2.1.resolve_right noI)))

omit h mk pay cab both in
theorem erasePrice (zero : w.q k=0) (i x : Nat) :
    sep w.sets w.q (w.cs.erase k) i x=sep w.sets w.q w.cs i x := by
  suffices ∀ L:List Nat,sep w.sets w.q (L.erase k) i x=sep w.sets w.q L i x from this _
  intro L
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases eq : a=k
    · subst a
      rw [List.erase_cons_head,sep,zero]
      split <;> grind
    rw [List.erase_cons_tail (by simpa using eq),sep,sep,ih]

include zero matrix
theorem coreEdge (mj : j∈w.cs.erase k) (aa : w.sets j i=true)
    (bb : w.sets j x=true) : (W).edge i x ↔ (N).edge i x := by
  change (Touch _ _ _ ∧ sep _ _ _ i x=_) ↔
    (Touch new.desk.shelf.M i x ∧ sep w.sets w.q (w.cs.erase k) i x=w.p i+w.p x)
  simp only [erasePrice zero,matrix,ForestLine.Touch,h.coreFrozen mk pay cab both mj aa bb,
    h.coreFrozen mk pay cab both mj bb aa]
  all_goals rfl

omit cab both pay matrix in
theorem corePositive (S : Nat→Prop) : (W).pos S ↔ (N).pos S := by
  constructor
  · rintro ⟨b,mb,pos,m⟩
    have ne : b≠k := by
      intro eq;subst b
      rw [zero] at pos
      grind
    exact ⟨b,h.escrow.unique.mem_erase_iff.mpr ⟨ne,mb⟩,pos,m⟩
  rintro ⟨b,mb,pos,m⟩
  exact ⟨b,List.mem_of_mem_erase mb,pos,m⟩

theorem coreUnique (mj : j∈w.cs.erase k) (inn : ∀x∈L,w.sets j x=true)
    (prior : ParityBR.Unique (W) (holes L i)) : ParityBR.Unique (N) (holes L i) := by
  refine Transfer.transfer (f:=id) (fun _=>rfl) (fun _=>Iff.rfl)
    (fun _ a _ b _=>h.coreEdge mk pay cab both zero matrix mj (inn _ a.1) (inn _ b.1)) ?_ ?_ prior
  · intro C pos
    exact .inr (.inr ⟨C,(h.corePositive (new:=new) mk zero C).mpr pos,fun _ _=>Iff.rfl⟩)
  intro C pos
  exact .inr (.inr ⟨C,(h.corePositive (new:=new) mk zero C).mp pos,fun _ _=>Iff.rfl⟩)

#print axioms coreFrozen
#print axioms coreEdge
#print axioms coreUnique
end PortChart.Exit.Station
