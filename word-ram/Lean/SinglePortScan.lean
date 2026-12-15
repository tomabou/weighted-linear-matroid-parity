import SinglePortRun
import RebuildStart

/-! Concrete connection to the v0.3 post-augmentation state. The next
local boundary read is an executable computation on the actual chart
and prices. Its empty branch computes and *executes* a valid dual step.
The encounter result is a tight matrix pair, not a prevalidated blossom
splice; this file does not assert that all encounters can be spliced. -/
namespace SinglePortScan
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision
  ParityPeelPass ParitySource ParityInvariantPost ParityInvariantPrice
  ParityUnperturb ParityInvariantCarry ParityConnectGate
  SinglePortOldSlots SinglePortLines SinglePortInterior SinglePortReady
  SinglePortFootprint SinglePortState RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildHistory RebuildFamily
  RebuildChildren RebuildVirtual RebuildPartition RebuildScan RebuildStart
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {g : Nat → Gate Nat}
  [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {π : Forget Q P}

omit [DecidableEq F] [LE Q] [LT Q] [DecidableEq Q] in
theorem fixedAll {s b : State F Q} {es : List (Op Q)} (r : Run s es b) :
    b.w.S = s.w.S ∧ b.w.G = s.w.G := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | cons e _ ih =>
    obtain ⟨a,b⟩ := fixed e
    exact ⟨ih.1.trans a,ih.2.trans b⟩

theorem lam (tr : ParityInvariant.Trace u sc π z) (w : Follow u sc π z) :
    Laminar (state tr w).w.S (state tr w).w.keys :=
  fun _ hk _ hj => z.slots.lam _ ((state tr w).keys hk) _ ((state tr w).keys hj)

theorem readPoint (tr : ParityInvariant.Trace u sc π z) (w : Follow u sc π z)
    {H i : Nat} (h : H ∈ z.new) (m : i ∈ ends (state tr w).w.G)
    (inside : (state tr w).w.S H i = true) :
    ∃ v : Endpt (Line z H), orig v = i := by
  obtain ⟨e,he,q⟩ := ParityTight.ends_iff.mp m
  rcases q with rfl|rfl
  · exact ⟨(⟨e,he,inside⟩,true),rfl⟩
  have same := (state tr w).w.real H (List.mem_append_right _ h) e he
  exact ⟨(⟨e,he,same.trans inside⟩,false),rfl⟩

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  [DecidableLE Q]

theorem cycle (qsc : Scalars Q) (tr : ParityInvariant.Trace u sc π z)
    (base : Basis (ParityPad.matrix u) u.rows B) (a : Prior z g)
    (sourceFree : ∀ J ∈ z.new, Normal z J)
    (routes : ∀ J ∈ z.new, ∀ v : Endpt (Line z J), ∃ L, Route z g J v L) :
    ∃ w : Follow u sc π z,
      let s := state tr w
      Feasible s.w s.cs s.M s.p ∧
      ∀ H ∈ z.new, H ∈ s.w.keys ∧ 0 < s.p.q H ∧ Full s H ∧
        (∀ _v : Endpt (Line z H),
          ∃ i j, scan qsc s H blank blank = .encounter i j ∧
            Conflict s H blank blank i j ∧ (i = tip s.w H ∨ j = tip s.w H)) ∧
        (∀ es b, Run s es b → (∀ e ∈ es, protects s.w.S H e) →
          Full b H ∧
          ∀ a' σ, Feasible b.w b.cs b.M b.p → Laminar b.w.S b.w.keys →
            InhabitedKeys b.w → H ∈ b.w.keys → 0 < b.p.q H →
            Bare b.w (children b.w H) a' →
            Sound b H a' σ (scan qsc b H a' σ)) := by
  obtain ⟨w,valid,init⟩ := SinglePortState.start tr base a sourceFree routes
  let s := state tr w
  refine ⟨w,valid,?_⟩
  intro H hh
  have waited : ∀ v : Endpt (Line z H), Waiting s H (orig v) := by
    intro v
    obtain ⟨X,Y,live,_⟩ := init _ hh v
    exact ⟨X,Y,live⟩
  have full : Full s H := by
    intro i hi inside
    obtain ⟨v,rfl⟩ := readPoint tr w hh hi inside
    exact waited v
  have root : H ∈ s.w.keys := List.mem_append_right _ hh
  have pos : 0 < s.p.q H := ((z.slots.select _).mp hh).2.1
  refine ⟨root,pos,full,fun v => RebuildStart.first qsc valid (lam tr w) (waited v),?_⟩
  intro es b r protect
  have fixed' := fixedAll r
  have nextFull : Full b H := by
    intro i hi inside
    rw [fixed'.2] at hi
    rw [fixed'.1] at inside
    exact survive r protect (full _ hi inside)
  exact ⟨nextFull,fun _ σ fv lm live m price bare =>
    sound qsc fv lm live m price nextFull bare σ⟩

#print axioms fixedAll
#print axioms lam
#print axioms readPoint
#print axioms cycle

end SinglePortScan
