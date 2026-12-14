import PortChartBoundaryGeodesic
/-! Every potential through-cut row is an exterior clone of its
actual old source.  Descendant gates are harmless even when several
copies have that same source. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


theorem below (ann : Annotated b G) (mk : k∈b.cs)
    (ml : l∈b.new) (ne : l≠k) (on : b.zones k (copies b side l)=true) :
    Below b.zones l k := by
  have a : b.zones k (copies b (!side) l)=true:=(twoSame ann ml mk ne side).symm.trans on
  have t:=foldSide ann ml side
  rcases ann.scan.lam _ mk _ (ports ann ml).mem with h|h|h
  · exact (t ((h _ on).trans (h _ a).symm)).elim
  · exact h
  exact (t ((h _ on).trans (h _ a).symm)).elim

theorem labelBelow (ann : Annotated b G) (mk : k∈b.cs)
    (ml : l∈b.new) (ne : l≠k) (sub : Below b.zones l k) :
    b.zones k (copies b side l)=true := by
  have t:=foldSide ann ml side
  cases a:b.zones l (copies b side l)
  · have p : b.zones l (copies b (!side) l)=true := by grind only
    exact (twoSame ann ml mk ne side).trans (sub _ p)
  exact sub _ a

theorem Origin.shadowCut (r : Origin b side i x o) (ann : Annotated b G)
    (mk : k∈b.cs) (on : b.zones k i=true)
    (off : b.zones k j=false) (flag : allows b i o j=true) :
    (∀ l∈b.cs,b.zones l i=true → b.zones l x=true) ∧
      ∀ z,b.zones k z=false → allows b i o z=true := by
  cases r with
  | first m => exact ⟨fun _ _ e=>e,fun _ _=>rfl⟩
  | @copy l ml =>
    have same : b.zones l (copies b side l)=b.zones l j:=of_decide_eq_true flag
    have ne : l≠k := by intro e;subst k; rw [on,off] at same; contradiction
    have sub:=below ann mk ml ne on
    have out : b.zones l (copies b side l)=false := by
      rw [same]
      exact Bool.eq_false_iff.mpr (fun h=>Bool.false_ne_true (off.symm.trans (sub _ h)))
    have x := splitMasks ann ml side
    have truth : b.zones l (shadow b side l)=true := by grind only
    constructor
    · intro t mt act
      have diff : l≠t := fun e=>by subst t;rw [out] at act;contradiction
      exact below ann mt ml diff act _ truth
    intro z hz
    apply _root_.decide_eq_true
    rw [out]
    exact (Bool.eq_false_iff.mpr (fun h=>Bool.false_ne_true (hz.symm.trans (sub _ h)))).symm

theorem Origin.constant (c : Origin b (!side) j y d) (ann : Annotated b G)
    (mk : k∈b.cs) (off : b.zones k j=false)
    (on : b.zones k i=true) (inner : b.zones k z=true) :
    allows b j d i=allows b j d z := by
  cases c with
  | first => rfl
  | @copy l ml =>
    have eq : b.zones l i=b.zones l z := by
      by_cases ne:l=k
      · subst l; exact on.trans inner.symm
      rcases ann.scan.lam _ mk _ (ports ann ml).mem with h|h|h
      · exact (h _ on).trans (h _ inner).symm
      · exact (Bool.false_ne_true (off.symm.trans (labelBelow ann mk ml ne h))).elim
      exact (h _ on).trans (h _ inner).symm
    simp only [allows,eq]

theorem Origin.constantBud (c : Origin b (!side) j y d) (ann : Annotated b G)
    (mk : k∈b.new) (off : b.zones k j=false)
    (on : b.zones k i=true) (ext : b.zones k (copies b side k)=false) :
    allows b j d i=allows b j d (copies b side k) := by
  cases c with
  | first => rfl
  | @copy l ml =>
    have ne:l≠k := by
      intro e
      subst l
      exact foldSide ann mk side (ext.trans off.symm)
    have eq : b.zones l i=b.zones l (copies b side k) := by
      have a:=(ports ann mk).mem
      have b₀:=(ports ann ml).mem
      rcases ann.scan.lam _ a _ b₀ with h|h|h
      · exact (h _ on).trans (labelBelow ann b₀ mk ne.symm h).symm
      · exact (Bool.false_ne_true (off.symm.trans (labelBelow ann a ml ne h))).elim
      have z : b.zones k (copies b (!side) k)=true := by
        have := foldSide ann mk side
        grind only
      exact ((h _ on).trans (h _ z).symm).trans (twoSame ann mk b₀ ne.symm side).symm
    simp only [allows,eq]

theorem clone (ann : Annotated b G) (mk : k∈b.cs)
    (r : Origin b side i x o) (on : b.zones k i=true)
    (flag : ∀ z,b.zones k z=false → allows b i o z=true)
    (c : Origin b (!side) j y d) (off : b.zones k j=false) :
    panel b side i j=panel b side x j := by
  have xx:=r.restrict ann mk (flag _ off) (by simp [on,off])
  rw [picture ann r c,picture ann (.first (r.base ann)) c,
      flag _ off,c.constant ann mk off on (xx.trans on)]
  rfl

theorem budClone (ann : Annotated b G) (mk : k∈b.new)
    (ext : b.zones k (copies b side k)=false)
    (c : Origin b (!side) j y d) (off : b.zones k j=false) :
    panel b side (copies b side k) j=panel b side (shadow b side k) j := by
  have r : Origin b side (copies b side k) (shadow b side k) (some k):=.copy mk
  have on : b.zones k (shadow b side k)=true := by
    have := splitMasks ann mk side
    grind only
  have flag : allows b (copies b side k) (some k) j=true := decide_eq_true (ext.trans off.symm)
  rw [picture ann r c,picture ann (.first (r.base ann)) c,flag,c.constantBud ann mk off on ext]
  rfl

#print axioms below
#print axioms labelBelow
#print axioms Origin.shadowCut
#print axioms Origin.constant
#print axioms Origin.constantBud
#print axioms clone
#print axioms budClone
end PortChart.Exit.Boundary
