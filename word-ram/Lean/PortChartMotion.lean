import PortChartOpenLaunch

/-! The signed infinitesimal law for each exposed bud. Elapsed time moves only the outer owner of a contracted unit, never an interior owner, while uncontracted endpoints move individually. -/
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

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

def reverseRole : Role → Role
  | .idle => .idle
  | .plus => .minus
  | .minus => .plus

structure Ports (a : Desk F P) (mark : Nat → Option Nat) (w : Books P) : Prop where
  cover : ∀ l∈w.cs,∃ d, mark (a.s.g.block (w.link l).1)=some d
  top : ∀ k d,mark k=some d→∃ l∈w.cs,
    (d=(w.link l).1 ∨ d=(w.link l).2) ∧
    ∀ i∈a.shelf.axes,w.sets l i=true ↔ a.s.g.block i=k ∧ i≠d
  sweep : ∀ k d,mark k=some d → ∀i∈a.shelf.axes,a.s.g.block i=k→i≠d→
    (a.s.candidate i=true ∨ a.s.g.role i=.idle)→a.s.g.role i=reverseRole (a.s.g.role d)

/-- The real per-block schedule. The mark is a raw label, not a new cut oracle. -/
def velocity (a : Desk F P) (mark : Nat → Option Nat) (δ : Lex P) (i : Nat) : Lex P :=
  match mark (a.s.g.block i) with
  | none => move (a.s.g.role i) 0 δ
  | some d => if i=d then move (a.s.g.role d) 0 δ else 0

def Books.tick (w : Books P) (a : Desk F P) (mark : Nat → Option Nat) (δ : Lex P) : Books P :=
  {w with
    p:=fun i=>w.p i + velocity a mark δ i
    q:=fun l=>w.q l + (velocity a mark δ (w.link l).1 + velocity a mark δ (w.link l).2)}

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem Network.ticked (h : Network u a mark w) :
    Network u (a.bump δ) mark (w.tick a mark δ) := by
  exact ⟨h.layout,⟨h.loc.scope,h.loc.block⟩,h.unique,h.whole,h.inner,h.real,h.own,h.marks⟩

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem Ports.ticked (h : Ports a mark w) :
    Ports (a.bump δ) mark (w.tick a mark δ) :=
  ⟨h.cover,h.top,h.sweep⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Network.atKey (h : Network u a mark w) (m : l∈w.cs) (eq : w.sets l i=true) :
    a.s.g.block (w.link l).1=a.s.g.block i := by
  have ne := (h.own l m l m).mpr rfl
  cases z : w.sets l (w.link l).1 with
  | true => exact h.loc.block l m _ _ z eq
  | false =>
    have on : w.sets l (w.link l).2=true := by grind
    exact (h.inner l m).trans (h.loc.block l m _ _ on eq)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Ports.unmarked (z : Ports a mark w) (h : Network u a mark w)
    (off : mark (a.s.g.block i)=none) (m : l∈w.cs) : w.sets l i=false := by
  obtain ⟨d,p⟩ := z.cover l m
  apply Bool.eq_false_iff.mpr
  intro on
  rw [h.atKey m on,off] at p
  contradiction

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem Ports.owner (z : Ports a mark w) (h : Network u a mark w)
    (u₀ : mark k=some d) (δ : Lex P) :
    ∃ l∈w.cs, (∀ i∈a.shelf.axes,w.sets l i=true ↔ a.s.g.block i=k ∧ i≠d) ∧
      (w.tick a mark δ).q l=w.q l + move (a.s.g.role d) 0 δ ∧
      ∀ r∈w.cs,r≠l→a.s.g.block (w.link r).1=k→(w.tick a mark δ).q r=w.q r := by
  obtain ⟨l,m,edge,mask⟩ := z.top k d u₀
  have hd := (h.marks k d u₀).2.1
  have diff : ∀ r∈w.cs,(w.link r).1≠(w.link r).2 := by
    intro r mr e;exact (h.own r mr r mr).mpr rfl (congrArg _ e)
  have evalV (i : Nat) (e : a.s.g.block i=k) :
      velocity a mark δ i=if i=d then move (a.s.g.role d) 0 δ else 0 := by
    unfold velocity;rw [e,u₀]
  refine ⟨l,m,mask,?_,?_⟩
  · have key : a.s.g.block (w.link l).1=k := by
      rcases edge with e|e
      · exact e ▸ hd
      exact (h.inner l m).trans (e ▸ hd)
    change w.q l + (_+_)=_
    rw [evalV _ key, evalV _ ((h.inner l m).symm.trans key)]
    have := diff l m
    split <;> split <;> grind
  intro r mr ne kr
  have kr' := (h.inner r mr).symm.trans kr
  have flag : w.sets l (w.link r).1=w.sets l (w.link r).2 :=
    Classical.byContradiction (fun n=>ne ((h.own l m r mr).mp n).symm)
  obtain ⟨x,y⟩ := h.axes mr
  have aa := mask _ x
  have bb := mask _ y
  have := diff r mr
  change w.q r + (_+_)=_
  rw [evalV _ kr,evalV _ kr']
  split <;> split <;> grind

#print axioms Ports.owner
end Exit
end PortChart
