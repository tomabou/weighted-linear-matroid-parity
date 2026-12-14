import BoardChronicle
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family Fork below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}

theorem forkSimple (v:Forest g f) {e : FiveRoundsLedger.Fork} (m:e∈f.forks) :
    e.left≠e.right := by
  have nd:=(List.nodup_append.mp v.once).2.1
  have pick (bs:List FiveRoundsLedger.Fork) (m:e∈bs) (h:(bs.flatMap kids).Nodup) :
      (kids e).Nodup := by
    induction bs with
    | nil => contradiction
    | cons b bs ih =>
      rw [List.flatMap_cons,List.nodup_append] at h
      rcases List.mem_cons.mp m with rfl|hi
      · exact h.1
      exact ih hi h.2.1
  exact fun p=>(List.nodup_cons.mp (pick _ m nd)).1 (List.mem_cons.mpr (.inl p))

/-- The only legal unary fork is over an original line, never a normal
    child. This supplies a second nonempty digit slot for a price tie. -/
theorem Placement.peer (p:Placement u w f label) (v:Forest (grand u) f)
    (m:k∈w.cs) (c:Child w j k) :
    (∃i,Gauge.Plain u w k i) ∨ ∃l,Child w l k ∧ j≠l := by
  have arc:Dir f (label k) (label j):=(p.stems _ m _).mpr (.inr ⟨_,c,rfl⟩)
  rcases arc with wrap|⟨e,me,r,_⟩
  · have l: label j∈f.singles := v.direct (List.mem_map.mpr ⟨_,wrap,rfl⟩)
    rw [p.base,List.mem_range] at l
    exact False.elim (Nat.not_lt_of_ge (p.high _ c.key) l)
  obtain ⟨y,mem,ne⟩ : ∃y∈kids e,label j≠y:=by
    by_cases yes:label j=e.left
    · exact ⟨e.right,List.mem_cons_of_mem _ List.mem_cons_self,
        fun d=>forkSimple v me (yes.symm.trans d)⟩
    exact ⟨e.left,List.mem_cons_self,yes⟩
  have a:Dir f (label k) y:=.inr ⟨e,me,r,mem⟩
  rcases (p.stems _ m y).mp a with plain|⟨l,c,e⟩
  · exact .inl ⟨_,plain⟩
  exact .inr ⟨l,c,fun eq=>ne ((congrArg label eq).trans e)⟩


#print axioms Placement.peer
end PortChart.Exit.Chronicle
