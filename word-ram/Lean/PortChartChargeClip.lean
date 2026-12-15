import PortChartChargeInsert
import PortChartBorderBound

/-! Full local stopping invariant under either masked clip orientation. The prices at the new names are exactly the two values computed by Book.fold; the source branch inserts no axes. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


namespace Exit
open ParityProgressWitness (height)
open ForestLine.Executable (Clip)
variable {J : Type} {S : J → Nat → Bool} {cs : List J} {q : J → Lex P}
    {p h : Nat → Lex P} {s : ForestLine.Executable.Shelf F} {e : Clip} {ds : Pairs Nat}

def install (p h : Nat → Lex P) (e : Clip) (i : Nat) : Lex P :=
  if i=e.tip then -h e.gate else if i=e.bud then h e.gate else p i

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem oldPrice (fresh : s.Fresh e) (m : i∈s.axes) : install p h e i=p i := by
  have ne := ForestLine.Executable.Shelf.freed fresh m
  rw [install,ite_eq_right ne.1,ite_eq_right ne.2]

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem vacantPrice (scope : ∀ k∈cs,∀ i,S k i=true→i∈s.axes)
    (free : i∉s.axes) : height S cs p q i=p i := by
  have empty := ParityProgressStep.empty_depth (q:=q) (S:=S) (cs:=cs) (x:=i)
    (fun k hk hi => False.elim (free (scope k hk _ hi)))
  rw [ParityProgressWitness.height,empty]; grind

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem clip (g : s.Grounded (normalized u) u.rows (ends (graph u))) (layout : s.Layout ds)
    (pay : Charges sc u s.B s.N s.D s.E S q cs p)
    (nn : ∀ k∈cs,0≤q k) (df : ∀ i j,s.M i j≠0→sep S q cs i j≤p i+p j)
    (fresh : s.Fresh e) (scope : ∀ k∈cs,∀ i,S k i=true→i∈s.axes)
    (uniform : ∀ k∈cs,∀ i j,S k i=true→S k j=true→e.inside i=e.inside j)
    (root : ∀ r,e.stem=some r→e.inside r=false ∧ e.inside e.gate=true ∧
      height S cs p q r+h e.gate=0 ∧ h e.gate=height S cs p q e.gate) :
    let z := s.applyClip e
    Feasible sc u z.B z.N z.D z.E z.M z.K S q cs (install p h e) := by
  have stay : ∀ i∈s.axes,install p h e i=p i := fun _ m => oldPrice fresh m
  have fixed (i j : Nat) (nz : s.M i j≠0) : install p h e i=p i ∧ install p h e j=p j :=
    ⟨stay i (List.mem_append_left _ (g.sparse.2 _ _ nz).1),
      stay j (List.mem_append_right _ (g.sparse.2 _ _ nz).2)⟩
  have atTip : install p h e e.tip = -h e.gate := ite_eq_left rfl
  have atBud : install p h e e.bud = h e.gate := by
    rw [install,ite_eq_right fresh.2.2.symm,ite_eq_left rfl]
  refine ⟨grounded (g.extend fresh) (layout.extend e),pay.extend g.part fresh stay ?_,nn,?_⟩
  · intro _ _
    refine ⟨by rw [atTip,atBud];grind,?_⟩
    intro k m _
    exact Bool.eq_iff_iff.mpr ⟨fun ht => False.elim (fresh.1 (scope _ m _ ht)),
      fun hb => False.elim (fresh.2.1 (scope _ m _ hb))⟩
  intro i j
  dsimp only [ForestLine.Executable.Shelf.applyClip]
  cases st : e.stem with
  | none =>
    intro nz
    rw [(fixed _ _ nz).1,(fixed _ _ nz).2]
    exact df _ _ nz
  | some r =>
    obtain ⟨out,inn,tie,eq⟩ := root r st
    have z : Border.Input s.M e.inside r e.gate e.tip e.bud S q cs p (install p h e) := by
      refine ⟨nn,df,fixed,?_,out,inn,?_,?_,?_⟩
      · exact fun i j _ split k m a b => False.elim (split (uniform _ m i j a b))
      · rw [←eq]; exact tie
      · rw [vacantPrice scope fresh.1,atTip]
        grind
      · rw [vacantPrice scope fresh.2.1,atBud];exact eq
    dsimp only
    split
    · exact fun nz => z.normal nz
    · exact fun nz => z.reversed nz

#print axioms clip
end Exit
end PortChart
