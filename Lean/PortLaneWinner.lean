import PortLaneRoot
import PortLaneLayout

/-! A cached nonzero lane is the actual leftmost minimum, not merely
a permissible endpoint choice. The empty branch is also exact. -/
namespace PortLaneWinner
open Lean.Grind PortChart ParityCode ParityMachine PortDeadlineTree
open PortDeadlineModel (HeapLayout)
open PortDeadlineStable (leaves same)
open PortDeadlineMerge (cell)
open ParityPrice (Lex)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [DecidableEq (Lex P)] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem winner (l : HeapLayout d) {base : Nat} (h : PortLaneLayout.Geometry l base x) :
    let w := x.index l.root
    (w=0 ∧ leaves (l.state x)=[]) ∨
    ∃ p due, w=PortLaneLayout.record base p ∧ 100≤w ∧
      (l.state x).at p=some (due,w) ∧
      (leaves (l.state x)).find? (same due)=some (due,w) ∧
      ∀ q c, (l.state x).at q=some c → due≤c.1 := by
  let w := x.index l.root
  change (w=0 ∧ _) ∨ _
  by_cases e : w=0
  · exact .inl ⟨e,PortDeadlineStable.none_leaves _ h.valid (by
      rw [l.state_best]; simp [cell,show x.index l.root=0 from e])⟩
  · have root : (l.state x).best=some (PortDeadlineMerge.key x w,w) := by
      rw [l.state_best]; simp [cell,show x.index l.root≠0 from e,w]
    obtain ⟨p,existsLane⟩ := (l.state x).best_present h.valid root
    have tag : w=PortLaneLayout.record base p := by
      have atp := existsLane
      rw [PortLaneLayout.at_cell] at atp
      obtain a | b := h.slots p
      · simp [cell,a] at atp
      · have nz : PortLaneLayout.record base p≠0 := by
          have := (PortLaneLayout.interval base p).1
          have := h.high
          omega
        simp [cell,b,nz] at atp
        exact atp.2.symm
    have high : 100≤w := by
      have := (PortLaneLayout.interval base p).1
      have := h.high
      omega
    refine .inr ⟨p,_,tag,high,existsLane,PortDeadlineStable.found_first _ h.valid root,?_⟩
    intro q c hit
    obtain ⟨k,seen,le⟩ := (l.state x).best_good h.valid q hit
    rw [root,Option.some.injEq] at seen
    rw [←seen] at le
    exact le

theorem run (l : HeapLayout d) {base root sender lane : Nat} (h : PortLaneLayout.Geometry l base x)
    (lo : 100≤root) (rp : x.index root=l.root) (hr : 100≤l.root)
    (sl : 100≤sender) (ll : 100≤lane) (sep : sender≠lane) :
    ∃ y, Runs sc u (PortLaneRoot.program root sender lane) x y 14 ∧
      ((y.index 83=0 ∧ leaves (l.state x)=[]) ∨
      ∃ p due, y.index 83=PortLaneLayout.record base p ∧
        y.index lane=y.index 83 ∧ y.index sender=x.index (y.index 83+2) ∧
        (l.state x).at p=some (due,y.index 83) ∧
        (leaves (l.state x)).find? (same due)=some (due,y.index 83)) := by
  have w := winner l h
  have eligible : x.index (x.index root)=0 ∨ 100≤x.index (x.index root) := by
    rw [rp]
    rcases w with ⟨z,_⟩ | ⟨_,_,_,v,_,_,_⟩
    · exact .inl z
    · exact .inr v
  obtain ⟨y,s,rd,save,_,_,_,_⟩ :=
    PortLaneRoot.run (sc:=sc) (u:=u) lo (rp ▸ hr) sl ll sep eligible
  rw [rp] at rd
  refine ⟨y,s,?_⟩
  rcases w with ⟨none,closed⟩ | ⟨r,due,tag,seen,hit,first,_⟩
  · exact .inl ⟨rd.trans none,closed⟩
  · have nz : y.index 83≠0 := by rw [rd]; omega
    exact .inr ⟨r,due,rd.trans tag,(save nz).1,(save nz).2,rd.symm ▸ hit,rd.symm ▸ first⟩

#print axioms winner
#print axioms run
end PortLaneWinner
