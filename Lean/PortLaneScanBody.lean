import PortLaneScanRun

/-! Real empty/winner flags for the scan body. No reading a matrix
entry after an empty root, and no additional probe after a hit. -/
namespace PortLaneScanBody
open Lean.Grind PortChart ParityCode ParityMachine
open PortLaneScanRun (body flag stopFlag probe)
open TensorBlocks (Table)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem empty (tab : Table) (root : Nat) (hi : 100≤root) (r : 100≤x.index root)
    (no : x.index (x.index root)=0) (enabled : x.index stopFlag=1) :
    ∃ y, Runs sc u (body tab root) x y 17 ∧ y.index flag=1 ∧ y.index stopFlag=1 := by
  obtain ⟨a,read,empty,_,fixed,_,_,_⟩ :=
    PortLaneRoot.run (sc:=sc) (u:=u) (sender:=100) (lane:=101) hi r
      (by decide) (by decide) (by decide) (.inl no)
  let b := setI a 65 0
  let y := setI b flag 1
  have hb : Runs sc u (block [.lit 65 0]) a b 1 := straight _ _ _ _
  have enabledA : a.index stopFlag=1 := (fixed stopFlag (by decide)).trans enabled
  have yes : test b (.le 83 65) := by
    simp [test,b,setI,put,empty,no]
  refine ⟨y,?_,?_,?_⟩
  · unfold body
    exact (read.seq (hb.seq (Runs.yes yes (straight sc u b [.lit flag 1]) _))).mono (by decide)
  · simp [y,setI,put]
  · exact enabledA

theorem selected (tab : Table) (root : Nat) {a z : Ctrl F P} {cost : Nat}
    (rootRead : Runs sc u (PortLaneRoot.program root 100 101) x a 14)
    (present : 0<a.index 83)
    (r : Runs sc u (probe tab) (setI a 65 0) z cost)
    (openFlag : z.index flag=0) (enabled : z.index stopFlag=1) :
    ∃ y, Runs sc u (body tab root) x y (cost+20) ∧ y.field=z.field ∧
      (y.field 1=0 → y=z) ∧
      (y.field 1≠0 → y.index flag=2 ∧ y.index stopFlag=1) ∧
      y.index flag=(if z.field 1=0 then 0 else 2) := by
  let b := setI a 65 0
  have hb : Runs sc u (block [.lit 65 0]) a b 1 := straight _ _ _ _
  have choose : ¬test b (.le 83 65) := by
    simp [test,b,setI,put]
    omega
  by_cases no : z.field 1=0
  · have zero : test z (.zero (.reg 1)) := no
    refine ⟨z,?_,rfl,(fun _ => rfl),(fun h => False.elim (h no)),by simpa [no] using openFlag⟩
    unfold body
    exact (rootRead.seq (hb.seq (Runs.no choose (r.seq (Runs.yes zero (Runs.skip _ _ _) _)) _))).mono (by omega)
  · have hit : ¬test z (.zero (.reg 1)) := no
    let y := setI z flag 2
    have store : Runs sc u (block [.lit flag 2]) z y 1 := straight _ _ _ _
    have mark : y.index flag=2 := by simp [y,setI,put]
    have hold : y.index stopFlag=1 := enabled
    refine ⟨y,?_,rfl,(fun h => False.elim (no h)),(fun _ => ⟨mark,hold⟩),by simpa [no] using mark⟩
    unfold body
    exact (rootRead.seq (hb.seq (Runs.no choose (r.seq (Runs.no hit store skip)) _))).mono (by omega)

#print axioms empty
#print axioms selected
end PortLaneScanBody
