import PortChartGaugeLegacy

/-! Preservation of unexposed interior coordinates under the actual masked copy and block inversion, allowing a nonzero direction toward the gate’s own bud. -/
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

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}

open ParityInstall (Schedule Tags build)
open ParityInsertAug (Product column)

omit [DecidableEq F] in
theorem Cloaked.install {f : Nat→Nat} {tag : Tags Nat}
    (quiet : Cloaked M X C p i) (side : ParityPeelPass.inside p i)
    (sch : Schedule X C f tag qs)
    (prior : ∀q∈qs,Before p q)
    (off : ∀q∈qs,let j:=tag.src q.row
        ¬ParityPeelPass.inside p j ∧ j≠p.row ∧ f j∈C ∧
        ¬ParityPeelPass.inside p (f j) ∧ f j≠p.col) :
    Cloaked (build tag f M qs) (X++qs.map Gate.col) (C++qs.map Gate.row) p i := by
  have eq (i : Nat) (mi : i∈X) (j : Nat) (mj : j∈C) :
      build tag f M qs i j=M i j :=
    ParityInstall.keep _ _ _ _ _ (fun q m e=>sch.rows _ m (e ▸ mi))
      (fun q m e=>sch.cols _ m (e ▸ mj))
  constructor
  · intro mi j mj out ne
    have old : i∈X := by
      rcases List.mem_append.mp mi with a|a
      · exact a
      obtain ⟨q,m,rfl⟩ := List.mem_map.mp a
      exact False.elim ((prior _ m).outC side)
    rcases List.mem_append.mp mj with a|a
    · exact (eq _ old _ a).trans (quiet.1 old _ a out ne)
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,yc,yo,yn⟩ := off _ m
    have e := ParityInstall.column (M:=M) sch yc m old
    unfold ParityInstall.FC at e
    rw [e,eq _ old _ yc,quiet.1 old _ yc yo yn,ite_self]
  intro mi j mj out ne
  have old : i∈C := by
    rcases List.mem_append.mp mi with a|a
    · exact a
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp a
    exact False.elim ((prior _ m).outR side)
  rcases List.mem_append.mp mj with a|a
  · exact (eq _ a _ old).trans (quiet.2 old _ a out ne)
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp a
  obtain ⟨xo,xn,_⟩ := off _ m
  have xc := sch.fromRow _ m
  have e := ParityInstall.line (M:=M) sch m old
  unfold ParityInstall.FR at e
  rw [e,eq _ xc _ old,quiet.2 old _ xc xo xn,ite_self]

omit [DecidableEq F] in
theorem Cloaked.retain {T : List Nat}
    (quiet : Cloaked M X C p i) (side : ParityPeelPass.inside p i)
    (prod : Product X Y T M N) (ny : Y.Nodup)
    (reg : ParityRank.Free (column X M) X Y) (cut : R⊆Y)
    (right : ∀j∈Y++T,j∉X→j∈C) (post : ∀j∈T,j∉Y)
    (pr : p.row∈Y) (pc : p.col∉Y) (away : Away p X Y) :
    Silent (ParityPeelMixed.pad R T N) p i := by
  constructor
  · intro j out ne
    rw [ParityPeelMixed.pad]
    split
    next both =>
      have iy := cut both.1
      have ix : i∈X := Classical.byContradiction (fun e=>away.2 _ iy e side)
      have off : ∀ y∈Y,y∉X→M i y=0 := by
        intro y my outside
        exact quiet.1 ix _ (right _ (List.mem_append_left _ my) outside)
          (away.2 _ my outside) (fun e=>pc (e ▸ my))
      rw [ParityPeelMixed.row_retained prod ny ix iy off both.2,column]
      split
      next _ =>
        have diff : i≠j := fun e=>out (e ▸ side)
        exact ite_eq_right (Ne.symm diff)
      next hx =>exact quiet.1 ix _ (right _ (List.mem_append_right _ both.2) hx) out ne
    rfl
  intro j out ne
  rw [ParityPeelMixed.pad]
  split
  next both =>
    have outside := post _ both.2
    have ix : i∉X := fun e=>away.1 _ e outside side
    have old := right _ (List.mem_append_right _ both.2) ix
    have off : ∀x∈X,x∉Y→M x i=0 := by
      intro x mx hy
      exact quiet.2 old _ mx (away.1 _ mx hy) (fun e=>hy (e ▸ pr))
    rw [ParityPeelMixed.col_retained prod ny reg both.2 ix off (cut both.1)]
    split
    next x=>exact quiet.2 old _ x out ne
    rfl
  rfl

#print axioms Cloaked.install
#print axioms Cloaked.retain
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

