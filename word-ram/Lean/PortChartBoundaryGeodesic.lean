import PortChartBoundaryLocation

/-! Projection of a copied edge across any named cut.  The two
old-to-copy offsets and the displayed segment form a cut-metric geodesic. -/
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


theorem splitMasks (ann : Annotated b G) (m : k∈b.new) (side : Bool) :
    b.zones k (copies b side k)≠b.zones k (shadow b side k) := by
  have h:=covers ann m
  have d:=ann.schedule.cross _ (current m)
  cases side
  · have z : (b.active k).mark (b.matching (src b k))=false:=d.2
    intro q
    have p:=((h (b.matching (src b k))).2).mp (decide_eq_true q)
    exact Bool.false_ne_true (z.symm.trans p)
  have z : (b.active k).mark (src b k)=true:=d.1
  intro q
  have p:=((h (src b k)).1).mp (decide_eq_true q)
  exact Bool.false_ne_true (p.symm.trans z)

theorem foldSide (ann : Annotated b G) (m : k∈b.new) (side : Bool) :
    b.zones k (copies b side k)≠b.zones k (copies b (!side) k) := by
  have p:=(splitKey (ports ann m) (ports ann m).mem).mpr rfl
  cases side
  · exact p
  exact p.symm

theorem twoSame (ann : Annotated b G) (m : k∈b.new)
    (e : l∈b.cs) (ne : k≠l) (side : Bool) :
    b.zones l (copies b side k)=b.zones l (copies b (!side) k) := by
  have p:=(ports ann m).other _ e ne.symm
  cases side
  · exact p
  exact p.symm

theorem Origin.restrict (r : Origin b side i x o) (ann : Annotated b G)
    (mk : k∈b.cs) (ac : allows b i o j=true) (off : b.zones k i≠b.zones k j) :
    b.zones k x=b.zones k i := by
  cases r with
  | first => rfl
  | @copy l ml =>
    have ne:l≠k:=by
      intro e
      subst k
      exact off (of_decide_eq_true ac)
    have z := (ports ann ml).other _ mk ne.symm
    have d:=ann.schedule.cross _ (current ml)
    have gm:=geom ann.scan.lam (ports ann ml) k mk
    cases side
    · have m:= (covers ann ml j).2.mp ac
      rcases gm with f|f
      · exact (off (f j m).symm).elim
      exact (f _ d.2).trans z.symm
    have m:= (covers ann ml j).1.mp ac
    rcases gm with f|f
    · exact (f _ d.1).trans z
    exact (off (f j m).symm).elim

theorem laminarBetween (ann : Annotated b G) (mk : k∈b.cs)
    (mi : b.zones k i=true) (mx : b.zones k x=true)
    (mj : b.zones k j=false) (my : b.zones k y=false)
    (ml : l∈b.cs) (change : b.zones l i≠b.zones l x) :
    b.zones l j=b.zones l y := by
  rcases ann.scan.lam k mk l ml with p|p|p
  · exact (change ((p _ mi).trans (p _ mx).symm)).elim
  · have a:=p j
    have z:=p y
    grind only
  exact (change ((p _ mi).trans (p _ mx).symm)).elim

theorem metric {cs : List Nat} (p : Nat→Lex P) {S : Nat→Nat→Bool}
    (left : ∀ l∈cs,S l i≠S l j → S l x=S l i)
    (right : ∀ l∈cs,S l j≠S l i → S l y=S l j)
    (single : ∀ l∈cs,S l i≠S l x → S l j=S l y) :
    sep S p cs x y=sep S p cs i x + sep S p cs i j + sep S p cs j y := by
  induction cs with
  | nil => simp only [sep];grind only
  | cons l cs ih =>
    have h:=ih (fun t mt=>left _ (List.mem_cons_of_mem _ mt))
      (fun t mt=>right _ (List.mem_cons_of_mem _ mt))
      (fun t mt=>single _ (List.mem_cons_of_mem _ mt))
    have a:=left _ List.mem_cons_self
    have c:=right _ List.mem_cons_self
    have e:=single _ List.mem_cons_self
    simp only [sep,h]
    grind only

theorem distance (ann : Annotated b G) (mk : k∈b.cs)
    (r : Origin b side i x o) (c : Origin b (!side) j y d)
    (on : b.zones k i=true) (off : b.zones k j=false)
    (hit : panel b side i j≠0) :
    b.zones k x=true ∧ b.zones k y=false ∧
    b.amount x y=b.amount i x+b.amount i j+b.amount j y ∧
    bothWays b.M side x y≠0 := by
  rw [picture ann r c] at hit
  split at hit
  · next q =>
    have ne : b.zones k i≠b.zones k j := by simp [on,off]
    have xx:=(r.restrict ann mk q.1 ne).trans on
    have yy:=(c.restrict ann mk q.2 ne.symm).trans off
    exact ⟨xx,yy,metric _ (fun _ m=>r.restrict ann m q.1)
      (fun _ m=>c.restrict ann m q.2) (fun _ m=>laminarBetween ann mk on xx off yy m),hit⟩
  contradiction

#print axioms splitMasks
#print axioms foldSide
#print axioms twoSame
#print axioms Origin.restrict
#print axioms laminarBetween
#print axioms metric
#print axioms distance
end PortChart.Exit.Boundary
