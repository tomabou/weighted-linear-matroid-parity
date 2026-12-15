import ForestGuided
/-! # Radix-exact observer for relative sender heights
Only relative prices are decoded. Their coefficient bound follows from
the actual catalogue, even when absolute auxiliary prices have carries.
-/
namespace WordRelative
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityRoute
  ForestTransport ForestLine.Executable

set_option linter.unusedSectionVars false
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
variable {F P : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P}
    {s t : Book P} {i j k r : Nat}


def balanced (z : Int) := (z+16)%32 - 16

def unroll (i : Nat) : List Nat → Int → Int
  | [],_ => 0
  | j::js,z => if i=j then balanced z else unroll i js ((z+16)/32)

theorem restore {f : Nat → Int} (sm : small f) (ls : List Nat)
    (i : Nat) (mi : i∈ls) : unroll i ls (code f ls) = f i := by
  induction ls with
  | nil => contradiction
  | cons j js ih =>
    have bd := sm j
    rw [unroll,ParityRoute.code]
    split
    next eq => subst i;unfold balanced;omega
    next neq =>
      rw [show (f j + 32 * code f js + 16) / 32 = code f js by omega]
      exact ih ((List.mem_cons.mp mi).resolve_left neq)

theorem absent (ls : List Nat) (i : Nat) (mi : i∉ls) (z : Int) :
    unroll i ls z = 0 := by
  induction ls generalizing z with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨neq,nm⟩ := _root_.not_or.mp (mt List.mem_cons.mpr mi)
    rw [unroll,ite_eq_right neq,ih nm]

/-- Semantic only. No observer on unbounded integers is charged as one RAM operation. -/
noncomputable def relative (sc : Scalars P) (s : Book P) (x i : Nat) :=
  unroll i s.ls (read sc (s.g.h x - s.origin))

noncomputable def height (sc : Scalars P) (s : Book P) (o : Nat → Int) (x i : Nat) :=
  o i + 2 * relative sc s x i

variable (h : s.Catalogue sc)

include h in
theorem radix (x : s.Sender) :
    read sc (s.g.h x.val - s.origin) = code (h.tree.digit x) s.ls :=
  decode sc (h.tree.encode h.equation x)

include h in
theorem exact (x : s.Sender) (i : Nat) :
    relative sc s x.val i = h.tree.digit x i := by
  rw [relative,radix h x]
  by_cases m : i∈s.ls
  · exact restore (h.tree.bounded x) _ _ m
  exact (absent _ _ m _).trans (h.tree.supported x _ m).symm

include h in
theorem root (o : Nat → Int) (x : s.Sender)
    (hp : h.tree.parent (h.tree.unit x) = none) (i : Nat) :
    height sc s o x.val i - o i = 2*h.tree.part x i := by
  rw [height,exact h x,h.tree.atRoot hp];omega

include h in
theorem child (o : Nat → Int) (x r : s.Sender)
    (hp : h.tree.parent (h.tree.unit x) = some r) (i : Nat) :
    height sc s o x.val i - height sc s o r.val i = 2*h.tree.part x i := by
  rw [height,height,exact h x,exact h r,h.tree.atChild hp];omega

include h in
theorem bound (o : Nat → Int) (x : s.Sender) (i : Nat) :
    -4 ≤ height sc s o x.val i - o i ∧ height sc s o x.val i - o i ≤ 4 := by
  rw [height,exact h x]
  have b := h.tree.bounded x i
  omega

theorem same (sc : Scalars P) (ls : t.ls=s.ls)
    (eq : (t.g.h j - t.origin).aux = (s.g.h k - s.origin).aux)
    (i : Nat) : relative sc t j i = relative sc s k i := by
  have readAux (x : Lex P) : read sc x = read sc ⟨0,x.aux⟩ := by
    rfl
  rw [relative,relative,ls,readAux (t.g.h j-t.origin),readAux (s.g.h k-s.origin),eq]

theorem move (sc : Scalars P) (ls : t.ls=s.ls) {δ : Lex P}
    (org : t.origin = s.origin - δ) (val : t.g.h j = s.g.h k - δ)
    (o d : Nat → Int) (i : Nat) :
    height sc t (fun i => o i-d i) j i = height sc s o k i - d i := by
  have eq : t.g.h j - t.origin = s.g.h k - s.origin := by rw [org,val];grind
  rw [height,height,same sc ls (congrArg Lex.aux eq)];omega

#print axioms exact
#print axioms root
#print axioms child
#print axioms move
end WordRelative
