import BoardFluxBalance
namespace PortChart.Exit
open Lean.Grind ParityBridge
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
namespace Boundary.Flow
variable {F Q : Type} [Field F] [IntModule Q] [LE Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [OrderedAdd Q] [LT Q] [Std.LawfulOrderLT Q]
  {N : Nat→Nat→F} {x y t r a i j k : Nat} {S : Nat→Bool}
  {xs : List Nat} {d : Nat→Nat→Q} {p A : Nat→Q}
  {α : Nat→F}



open ParityConnectGate (Laminar)
structure Garden where
  cuts : List Nat
  set : Nat→Nat→Bool
  t : Nat→Nat
  b : Nat→Nat
  a : Nat→Nat
  z : Nat→Nat
  lam : Laminar set cuts
  tip : ∀i∈cuts,set i (t i)=true
  outer : ∀i∈cuts,set i (b i)=false
  legacy : ∀i∈cuts,set i (a i)=true
  share : ∀i∈cuts,∀j∈cuts,i≠j→set j (t i)=set j (b i)
  twin : ∀i∈cuts,∀j∈cuts,i≠j→set j (a i)=set j (z i)

namespace Garden
variable {g : Garden} {l : Nat}

def Wide (g : Garden) (k x : Nat) := g.set k x=true ∨ x=g.z k

def Away (g : Garden) (k y : Nat) :=
  (g.set k y=false ∧ y≠g.b k) ∨ ∃j∈g.cuts,y=g.t j

structure Shell (g : Garden) (N : Nat→Nat→F) : Prop where
  sym : ∀x y,N x y=N y x
  front : ∀i∈g.cuts,∀y,g.set i y=false → y≠g.b i → N (g.t i) y=0
  blank : ∀i∈g.cuts,∀j∈g.cuts,N (g.t i) (g.t j)=0

variable (q : Shell g N) (mk : k∈g.cuts) (mi : i∈g.cuts)
  (ir : g.set i r=true) (away : g.Away k y)
  (xw : g.Wide k x) (xo : g.set i x=false)
  (hit : N y (g.t i)≠0)

include q mk mi ir away hit xw xo
theorem reverseGap : (∀z,g.Wide k z→g.set i z=false) ∧
    g.set k r=false ∧ r≠g.b k := by
  rcases away with ⟨off,ne⟩|⟨l,m,rfl⟩
  case inr => exact False.elim (hit (q.blank l m i mi))
  have diff : i≠k := by
    rintro rfl
    exact hit ((q.sym _ _).trans (q.front _ mk y off ne))
  have crosses := q.sym y (g.t i)
  have center : g.set i y=true ∨ y=g.b i := by
    by_cases yes:g.set i y=true
    · exact .inl yes
    exact .inr (Classical.byContradiction (fun no=>
      hit (crosses.trans (q.front i mi y (Bool.eq_false_iff.mpr yes) no))))
  rcases g.lam _ mk _ mi with u|u|u
  · apply False.elim
    apply Bool.false_ne_true
    apply xo.symm.trans
    rcases xw with e|rfl
    · exact u _ e
    exact (g.twin k mk i mi diff.symm).symm.trans (u _ (g.legacy k mk))
  · apply False.elim
    apply Bool.false_ne_true
    apply off.symm.trans
    rcases center with e|rfl
    · exact u _ e
    exact (g.share i mi k mk diff).symm.trans (u _ (g.tip i mi))
  refine ⟨?_,Bool.eq_false_iff.mpr (fun e=>Bool.false_ne_true ((u _ e).symm.trans ir)),?_⟩
  · intro z e
    rcases e with e|rfl
    · exact u _ e
    exact (g.twin k mk i mi diff.symm).symm.trans (u _ (g.legacy k mk))
  rintro rfl
  exact Bool.false_ne_true ((u _ (g.tip k mk)).symm.trans ((g.share k mk i mi diff.symm).trans ir))

end Garden
end Boundary.Flow


#print axioms Boundary.Flow.Garden.reverseGap
end PortChart.Exit
