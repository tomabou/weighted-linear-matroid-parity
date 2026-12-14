import PortChartEscrow

/-! The new cut occupies the old fused blocks and its tip, never its bud. Every still-issued active mark is outside all older cuts and the possible new cut. No lookup on a dead label is used. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ForestLine.Executable.Desk (Response)
variable {w : Books P}

/-- Actual cut support, not the total block-test on unallocated names. -/
def area (a : Desk F P) (c : Cutout) (t i : Nat) :=
  decide (i=t ∨ i∈a.shelf.axes ∧ a.s.g.block i∈c.keys a.s.g.block)

def joint (a : Desk F P) (t b r : Nat) := if r∈a.shelf.rows then (t,b) else (b,t)

def Books.attach (w : Books P) (k : Nat) (U : Nat → Bool) (z : Nat × Nat)
    (p : Nat → Lex P) : Books P where
  cs := k::w.cs
  sets := widen w.sets k U
  q := credit w.q k
  p := p
  link := fun l => if l=k then z else w.link l

def Books.folder (w : Books P) (a : Desk F P) (c : Cutout) (t b : Nat) : Books P :=
  let p := install w.p a.s.g.h (a.tag c t b)
  match a.s.before c with
  | none => { w with p := p }
  | some r => w.attach (Desk.spare w.cs) (area a c t) (joint a t b r) p

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem Books.atOld {U : Nat → Bool} {z : Nat × Nat} {p : Nat → Lex P}
    (free : k∉w.cs) (old : l∈w.cs) :
    (w.attach k U z p).link l=w.link l ∧ (w.attach k U z p).sets l=w.sets l ∧
      (w.attach k U z p).q l=w.q l := by
  have ne : l≠k := fun he => free (he ▸ old)
  simp only [attach,credit,widen,ite_eq_right ne,and_self]

omit [LE P] [DecidableLE P] in
theorem Books.axesAt {U : Nat → Bool} {z : Nat × Nat} {p : Nat → Lex P}
    (free : k∉w.cs) : (w.attach k U z p).ds=z::w.ds := by
  change (k::w.cs).map (w.attach k U z p).link=_
  rw [List.map_cons,show (w.attach k U z p).link k=z from ite_eq_left rfl]
  exact congrArg (List.cons z) (List.map_congr_left fun _ m => (atOld free m).1)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem atBud (fresh : a.shelf.Fresh (a.tag c t b)) : area a c t b=false := by
  have ne : b≠t := fresh.2.2.symm
  have no : b∉a.shelf.axes := fresh.2.1
  simp [area,ne,no]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem atTip (a : Desk F P) (c : Cutout) (t : Nat) : area a c t t=true := by simp [area]

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem areaOld (fresh : a.shelf.Fresh (a.tag c t b))
    (mi : i∈a.shelf.axes) (mj : j∈a.shelf.axes) (same : a.s.g.block i=a.s.g.block j) :
    area a c t i=area a c t j := by
  have ni : i≠t := (ForestLine.Executable.Shelf.freed fresh mi).1
  have nj : j≠t := (ForestLine.Executable.Shelf.freed fresh mj).1
  simp only [area,ni,nj,mi,mj,same]

omit [DecidableEq F] [DecidableLE P] in
theorem sameBlock (fresh : a.shelf.Fresh (a.tag c t b))
    (mi : i∈a.shelf.axes) (mj : j∈a.shelf.axes) (same : a.s.g.block i=a.s.g.block j) :
    (a.clip c t b).s.g.block i=(a.clip c t b).s.g.block j := by
  change (a.s.fold c t b).g.block i=(a.s.fold c t b).g.block j
  rw [(Book.oldAxis fresh mi).2,(Book.oldAxis fresh mj).2]
  simp only [ForestLine.Executable.Cutout.fuse,same]

omit [DecidableEq F] [DecidableLE P] in
theorem areaInside (fresh : a.shelf.Fresh (a.tag c t b)) (stem : a.s.before c=some r)
    (occ : area a c t i=true) :
    i∈(a.clip c t b).shelf.axes ∧ (a.clip c t b).s.g.block i=a.s.tipKey c := by
  rcases _root_.of_decide_eq_true occ with h|⟨m,inside⟩
  · subst i
    refine ⟨ForestLine.Executable.Shelf.axisRead.mpr (.inr ⟨?_,.inl rfl⟩),(a.s.stemKey c t b).1⟩
    change a.s.before c≠none
    rw [stem];exact Option.some_ne_none _
  exact ⟨ForestLine.Executable.Shelf.axisRead.mpr (.inl m),
    (Book.oldAxis fresh m).2.trans (Book.fused inside)⟩

omit [DecidableEq F] [DecidableLE P] in
theorem Network.afterMark (old : Network u a mark w)
    (fresh : a.shelf.Fresh (a.tag c t b)) (m : Response.fuse.next a c b mark k=some i) :
    i∈(a.clip c t b).shelf.axes ∧ (a.clip c t b).s.g.block i=k ∧
      (∀ j∈w.cs,w.sets j i=false) ∧ area a c t i=false := by
  rw [Response.next] at m
  split at m
  next root =>
    cases st : a.s.before c with
    | none => rw [st] at m; contradiction
    | some r =>
      rw [st,Option.map_some] at m
      have eq : b=i := Option.some.inj m
      subst i
      refine ⟨ForestLine.Executable.Shelf.axisRead.mpr (.inr ⟨?_,.inr rfl⟩),
        (a.s.stemKey c t b).2.trans root.symm,?_,atBud fresh⟩
      · change a.s.before c≠none;rw [st];exact Option.some_ne_none _
      exact fun j mj=>Bool.eq_false_iff.mpr (fun on=>fresh.2.1 (old.loc.scope _ mj _ on))
  split at m
  · contradiction
  next no =>
    obtain ⟨live,key,off⟩ := old.marks k i m
    have outside : a.s.g.block i∉c.keys a.s.g.block := by rw [key];exact no
    have ne : i≠t := (ForestLine.Executable.Shelf.freed fresh live).1
    refine ⟨ForestLine.Executable.Shelf.axisRead.mpr (.inl live),
      (Book.oldAxis fresh live).2.trans ((ite_eq_right outside).trans key),off,?_⟩
    simp [area,ne,outside]

#print axioms Network.afterMark
end Exit
end PortChart
