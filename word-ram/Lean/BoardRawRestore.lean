import BoardRawTransfer
/-!
Retire on the raw log, without any full-ledger recolouring step. The
conditional fold and the new parent chain depend only on exposed sites.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

open ParitySenderTrack ParityGrowthFork ParityUnits
namespace Calibration
variable (u : Calibration s b k r g m sc δ)
  (lay : Inside q G b k g) (h : Thread (s.before b δ) b k g r m sc δ q pool e p xs)
local notation "Z" => (s.openArm b k m δ q pool r p xs)
local notation "Y" => (Log.openArm (s.before b δ) b k m δ q pool r p xs)
include u lay h
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem resonance (ready : Partial (Y).desk sc) :
    Signal (Y).desk r p ↔ Signal (Z).desk r p := by
  have v := u.sameOpen lay h ready
  have l := ready.book.candidate (h.starts u.priced lay)
  have z := ready.book.candidate h.emitter.1
  rw [Log.tintOpen] at l z ⊢
  change BoardHeight.h b r + BoardHeight.h b p = 0 ∧ Touch (Z).desk.shelf.M r p ↔ _
  rw [v.candidate r l,v.candidate p z]
  exact Iff.rfl

theorem finishIf [DecidableEq F] [DecidableEq P]
    (good : ParentReady b k) (seq : Along q G pool g e p xs)
    (ready : Partial (Y).desk sc) (rig : Rigid q G b)
    (names : Log.mustFold (Z).desk p r = true → s.FreePair t d) :
    Restored s ((Z).finishArm r p xs t d) sc δ (s.remaining b k m q xs) := by
  have ct : (Y).desk.waiting.Perm
      ((s.before b δ).desk.waiting ++ (s.before b δ).remaining b k m q xs) := h.counts u.priced lay
  rw [Log.tintOpen] at ct
  have sub : (Z).desk.waiting ⊆ s.desk.waiting ++ s.remaining b k m q xs :=
    fun _ hi => ct.mem_iff.mp hi
  have nd := Log.separate (s:=s) (b:=b) (m:=m) (q:=q) (xs:=xs)
  have test : Log.mustFold (Z).desk p r = true ↔ Signal (Z).desk r p := by
    unfold Log.mustFold
    rw [decide_eq_true_eq]
    exact Iff.rfl
  have hist := u.history good lay h
  have same := u.sameOpen lay h ready
  unfold Log.finishArm
  split
  next yes =>
    have got := h.unsealed u.priced lay seq ready rig good.guards
    have start := h.starts u.priced lay
    have out := h.outside u.priced lay
    have reg := h.placed
    have pair := Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs)
      (t:=t) (d:=d) u.priced (names yes)
    rw [Log.tintOpen] at got start out reg pair
    have v : (Z).desk.Unsealed sc := same.opposed.unsealed got
    have tree : Fork v.family r p (conduit r xs) :=
      branch (.last start) (Log.Packed.arm h.route reg.strip v.family rfl) rfl out (by simp)
    obtain ⟨ot,od,diff,ut,ud⟩ := pair
    have fresh : (Z).desk.shelf.Fresh ((Z).desk.tag (conduit r xs) t d) := ⟨ot,od,diff⟩
    have plan := v.book.plan rfl rfl tree (v.free fresh)
    have live := v.clipped rfl rfl tree out (test.mp yes).1 fresh
    have idle : ((Z).fold (conduit r xs) t d).desk.waiting ⊆
        s.desk.waiting ++ s.remaining b k m q xs :=
      fun _ hi => sub (Desk.waitingLocal (e:=.fuse) fresh hi)
    exact ⟨.thenDo hist (.contract v.book plan fresh ut ud),live.1,idle,
      Desk.released (fun _ mi => List.mem_append.mp (idle mi)),nd⟩
  next no =>
    have clear := h.clear u.priced lay seq ready rig good.guards
      (mt (u.resonance lay h ready).mp (mt test.mpr no))
    rw [Log.tintOpen] at clear
    exact ⟨hist,same.opposed.live clear,sub,Desk.released (fun _ mi => List.mem_append.mp (sub mi)),nd⟩

#print axioms resonance
#print axioms finishIf
end Calibration
end BoardCalendar
