import PortWordStock
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A pulse of either sign changes only a whole-block quota. Both
gaining and losing that quota are immaterial for the local matching.
No Forward, minimum-step, or global-positivity assumption is used. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
open Sweeper (Weather Witness Clear Pass Repair)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {F P : Type} {u : Input F P} {a : Desk F P} {s z : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat} {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}
open ParityBR ParityBRUnique ParitySenderCuts
open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {δ : Lex P}


namespace Ward
variable (q : Ward u s.desk w i b L) (h : Station sc u s w)
  (mb : s.mark (s.desk.s.g.block i)=some b)
include q h mb

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem uniform (m : k∈w.cs)
    (change : (w.tick s.desk s.mark δ).q k≠w.q k) :
    (∀ j∈L,w.sets k j=true) ∨ (∀ j∈L,w.sets k j=false) := by
  by_cases same : s.desk.s.g.block (w.link k).1=s.desk.s.g.block i
  · obtain ⟨l,_,mask,_,other⟩ := h.ports.owner h.escrow.toNetwork mb δ
    have eq : k=l := Classical.byContradiction (fun ne=>change (other k m ne same))
    subst l
    exact .inl (fun j mj=>(mask _ (q.axis mj)).mpr ⟨q.group _ mj,
      fun e=>(List.nodup_cons.mp q.nd).1 (e ▸ mj)⟩)
  exact .inr (fun j mj=>Bool.eq_false_iff.mpr
    (fun on=>same ((h.escrow.atKey m on).trans (q.group _ mj))))

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem pulse (δ : Lex P) :
    Ward u (s.desk.bump δ) (w.tick s.desk s.mark δ) i b L := by
  refine ⟨q.here,q.nd,q.axis,q.group,⟨q.whole.real,q.whole.saved⟩,?_⟩
  apply Transfer.transfer (f:=id) (fun _=>rfl) (fun _=>Iff.rfl) _ _ _ q.only
  · intro j mj l ml ne
    exact h.ports.tickEdge h.escrow.toNetwork
      ((congrArg s.mark (q.group _ mj.1)).trans mb) (q.axis mj.1) (q.axis ml.1)
      ((q.group _ mj.1).trans (q.group _ ml.1).symm) ne
  · rintro _ ⟨k,m,pos,rfl⟩
    by_cases eq : (w.tick s.desk s.mark δ).q k=w.q k
    · exact .inr (.inr ⟨_,⟨k,m,eq ▸ pos,rfl⟩,fun _ _=>Iff.rfl⟩)
    rcases q.uniform h mb m eq with all|off
    · exact .inr (.inl (fun _ m=>all _ m.1))
    exact .inl (fun _ _ v _=>False.elim (Bool.false_ne_true ((off _ v.1.1).symm.trans v.2)))
  rintro _ ⟨k,m,pos,rfl⟩
  by_cases eq : (w.tick s.desk s.mark δ).q k=w.q k
  · exact .inr (.inr ⟨_,⟨k,m,eq.symm ▸ pos,rfl⟩,fun _ _=>Iff.rfl⟩)
  rcases q.uniform h mb m eq with all|off
  · exact .inr (.inl (fun _ m=>all _ m.1))
  exact .inl (fun _ _ v _=>False.elim (Bool.false_ne_true ((off _ v.1.1).symm.trans v.2)))

end Ward

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem WordStock.clock (p : WordStock u s w xs) (h : Station sc u s w) (δ : Lex P) :
    WordStock u (s.shift δ) (w.tick s.desk s.mark δ) xs := by
  intro i b ci tag ne
  obtain ⟨q,full⟩ := p i b ci tag ne
  exact ⟨q.pulse h tag δ,full⟩

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem WordReserve.clock (p : WordReserve u s w xs) (h : Station sc u s w) (δ : Lex P) :
    WordReserve u (s.shift δ) (w.tick s.desk s.mark δ) xs :=
  fun _ _ ci mb ne=>(p _ _ ci mb ne).pulse h mb δ

#print axioms Ward.uniform
#print axioms Ward.pulse
#print axioms WordStock.clock
#print axioms WordReserve.clock
end PortChart.Exit

