import PortContact
import ParityPriceClosed

/-! A name-space adapter for the ordinary growth library. It supplies the number of contiguous lines only; we never claim the virtual padding matrix is the actual augmented matrix. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open ParityGrowth (frame ids source start)
open ParityGuard (Frame)
variable {F P : Type} {u : Input F P} {x : Ctrl F P} {i j r s : Nat}

/-- Only used as a label count in Growth and PriceClosed. -/
def labelsFor (u : Input F P) := {u with g := u.g+u.m}

theorem numLines (u : Input F P) : count (labelsFor u) = grand u := by
  unfold grand count labelsFor; simp; omega

theorem namesRange (u : Input F P) : ids (labelsFor u) = List.range (grand u) :=
  congrArg List.range (numLines u)

theorem marked (even : u.m%2=0) (hi : i < grand u) :
    source (roots u) i = true ↔ count u ≤ i := by
  by_cases l : i < count u
  · have ord : pair i ∈ ordinary u := by
      change pair i ∈ ParityCollision.lines u
      rw [ParityPriceDigits.listed]
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr l,rfl⟩
    simp [source,(inputIdle even ord).1,Nat.not_le.mpr l]
  · have p := unitPlus (memberLaunch u even l hi)
    simp [source,p.1,show count u ≤ i by omega]

theorem frameRoles (even : u.m%2=0) (h : Nat → Lex P) (v : Nat) :
    (frame (labelsFor u) (roots u) h start).role v = roles u v := by
  have l := bounds even
  have m := totalColumns u even
  simp only [frame,namesRange,List.mem_range,start,ite_true,roles]
  split
  · rename_i hv
    simp only [marked even hv]
    split <;> split <;> first | rfl | omega
  · split <;> first | rfl | omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem frameSource (even : u.m%2=0) :
    frame (labelsFor u) (roots u) (before u x).h start = before u x := by
  have eq : (frame (labelsFor u) (roots u) (before u x).h start).role = roles u :=
    funext (frameRoles even _)
  exact congrArg (fun r => Frame.mk (fun j : Nat => j/2) (fun j => decide (j ∈ roots u))
    r (before u x).h) eq

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem frameCurrent (even : u.m%2=0) :
    frame (labelsFor u) (roots u) (shifted u x).h start = shifted u x := by
  have eq : (frame (labelsFor u) (roots u) (shifted u x).h start).role = roles u :=
    funext (frameRoles even _)
  exact congrArg (fun r => Frame.mk (fun j : Nat => j/2) (fun j => decide (j ∈ roots u))
    r (shifted u x).h) eq

omit [DecidableEq F] [LE P] [DecidableLE P] in
theorem sameMotion (even : u.m%2=0) :
    ParityPricePlain.moved (labelsFor u) (table u x) (before u x).h start (best x) =
    (shifted u x).h := by
  unfold ParityPricePlain.moved
  change (ParityGuard.advance (frame (labelsFor u) (roots u) (before u x).h start) _).h = _
  rw [frameSource even]
  rfl

theorem noCuts (h : Ready sc u x) (even : u.m%2=0) :
    ParityPriceMotion.cuts (labelsFor u) (table u x) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro k _
  simp only [ParityPriceMotion.wrapped,Bool.and_eq_true,decide_eq_true_eq]
  rintro ⟨_,nz|nz⟩
  · have off := (point h.beginState even (i:=2*k) (j:=2*k+1) nz).1
    change 2*k/2 ≠ (2*k+1)/2 at off
    omega
  · have off := (point h.beginState even (i:=2*k+1) (j:=2*k) nz).1
    change (2*k+1)/2 ≠ 2*k/2 at off
    omega

theorem df (h : Ready sc u x) (even : u.m%2=0) :
    ParityPricePlain.DF (labelsFor u) (table u x) (shifted u x).h (best x) := by
  intro r s nz
  have off := (point h.beginState even (i:=r) (j:=s) nz).1
  have v := h.event.current r s off nz
  simp only [ParityPricePlain.physical,noCuts h even,ParityShieldPort.depth,ParityBud.sep,
    AddCommMonoid.add_zero]
  exact v

variable [Std.IsLinearOrder P] [OrderedAdd P]

/-- v0.3 PriceClosed.scanned needs only panel support for this step. -/
theorem panelScan (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F)
    (h : Nat → Lex P) (s : ParityGrowth.State) (δ : Lex P)
    (support : ∀ i j, t.M i j ≠ 0 → i ∈ t.B ∧ j ∈ t.N)
    (first : ParityGuard.First (frame u t.B h s) noCaps t.M (δ+δ)) :
    ParityPriceClosed.step u sc t h s = some δ := by
  obtain ⟨i,j,c,q,nz⟩ := first.1.resolve_left (by simp [noCaps,ParityProgressNext.limit])
  obtain ⟨hi,hj⟩ := support i j nz
  have inside : (i,j) ∈ ParityPriceRun.panel t := by simp [ParityPriceRun.panel,hi,hj]
  have ok := (ParityPriceClosed.usable_iff u (t:=t) (h:=h) (s:=s) i j).mpr ⟨c,nz⟩
  have result := ParityEnumerate.best_spec (ParityPriceClosed.usable u t h s)
    (ParityPriceClosed.due u t h s) (ParityPriceRun.panel t)
  unfold ParityPriceClosed.step
  cases z : ParityEnumerate.best (ParityPriceClosed.usable u t h s) (ParityPriceClosed.due u t h s)
      (ParityPriceRun.panel t) with
  | none => rw [z] at result; exact False.elim (result _ inside ok)
  | some p =>
    obtain ⟨a,b⟩ := p
    rw [z] at result
    obtain ⟨_,allow,least⟩ := result
    obtain ⟨can,entry⟩ := (ParityPriceClosed.usable_iff u a b).mp allow
    have lo : δ+δ ≤ ParityPriceClosed.due u t h s (a,b) :=
      first.2 _ (.inr ⟨a,b,can,rfl,entry⟩)
    have hi' := least _ inside ok
    change ParityPriceClosed.due u t h s (i,j) = _ at q
    have := ParityPrice.halves sc (ParityPriceClosed.due u t h s (a,b))
    rw [Option.map_some]
    congr 1
    grind

theorem agrees (h : Ready sc u x) (even : u.m%2=0) :
    ParityPriceClosed.step (labelsFor u) sc (table u x) (before u x).h start = some (best x) := by
  refine panelScan _ _ _ _ _ _ h.beginState.ready.panel ?_
  change ParityGuard.First (frame (labelsFor u) (roots u) (before u x).h start) _ _ _
  rw [frameSource even]
  exact h.event.timed

#print axioms agrees
#print axioms df
#print axioms sameMotion
end PortEvent
