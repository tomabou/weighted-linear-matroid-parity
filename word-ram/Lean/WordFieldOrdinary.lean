import WordFieldRank
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
open PortChart.Exit.Chronicle (Priced reward)
open PortLedger (Record)
open ForestLine.Executable.Desk (Response)
variable {t : Nat} {C : Cutout} {D E : Record}

theorem latchStep (v : s.desk.shelf.Sparse)
    (fr : s.desk.shelf.Fresh (s.desk.tag C t d)) (pl : s.desk.s.Plan C t d) :
    Change s (latch s C t d) (birth s.desk.shelf (s.desk.tag C t d)) (Evict.donors s.desk s.mark C) := by
  constructor
  · intro l k ml mk own keep
    have p:=Evict.inactive fr pl (show Evict.Stable s.desk s.mark l k from ⟨ml,own⟩) keep
    exact ⟨p.1,Shelf.axisRead.mpr (.inl mk),p.2⟩
  intro i _ j _
  exact congrFun (congrFun (born v fr) i) j

theorem swing (s : Frontline F P) (i j : Nat) :
    Change s ⟨s.desk.swing i j,s.mark,s.pool⟩
      (.project (s.desk.s.g.pos i) i j (s.desk.s.entry i)) [] := by
  refine ⟨fun _ _ m n p _=>⟨m,n,p⟩,?_⟩
  intro l _ k _
  exact congrFun (congrFun (project s.desk.shelf.M (s.desk.operation i j)) l) k

theorem scrub (s : Frontline F P) (i j : Nat) :
    Change s ⟨s.desk.scrub i j,s.mark,s.pool⟩
      (.project (s.desk.s.g.pos (s.desk.s.entry i)) (s.desk.s.entry i) j i) [] := by
  refine ⟨fun _ _ m n p _=>⟨m,n,p⟩,?_⟩
  intro l _ k _
  exact congrFun (congrFun (project s.desk.shelf.M (s.desk.clearOp i j)) l) k

theorem rise (s : Frontline F P) (i j : Nat) : Change s (s.rising i j) .idle [] := by
  refine ⟨fun _ _ m n p _=>⟨m,n,p⟩,?_⟩
  intro l _ k _
  exact congrFun (congrFun (idle s.desk.shelf.M) l) k

def Single (s z : Frontline F P) (D E : Record) :=
  ∃ p ds, Change s z p ds ∧ 2*ds.length+reward D≤reward E

theorem join (h : Station sc u s w) (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d))
    (paid : Priced s w (w.fuse s i j t d) D E) : Single s (s.fuseAt i j t d) D E := by
  let C := s.desk.indexedFork i j
  have v:=h.armed.ready.live
  have fork:=v.forkRead hit same
  obtain ⟨r,stem⟩:=h.plain.normal v fork (v.found hit).2.2
  have plan:=v.book.plan (b:=v.family) rfl rfl fork (v.free fr)
  change Priced s w (w.respond s.desk C t d (s.desk.route s.mark C)) D E at paid
  change Single s ⟨(s.desk.route s.mark C).apply s.desk C t d,
    (s.desk.route s.mark C).next s.desk C d s.mark,s.pool⟩ D E
  cases e : s.desk.route s.mark C with
  | swing l k =>
    refine ⟨_,_,swing s l k,?_⟩
    rw [e] at paid
    change Priced s w w D E at paid
    simp only [Priced,ite_true] at paid
    rw [paid];simp
  | scrub l k =>
    refine ⟨_,_,scrub s l k,?_⟩
    rw [e] at paid
    change Priced s w w D E at paid
    simp only [Priced,ite_true] at paid
    rw [paid];simp
  | fuse =>
    refine ⟨_,_,latchStep v.sparse fr plan,?_⟩
    rw [e] at paid
    change Priced s w (w.folder s.desk C t d) D E at paid
    have ne : (w.folder s.desk C t d).cs≠w.cs := by
      rw [Books.folder,show s.desk.s.before C=some r from stem]
      simp [Books.attach]
    rw [Priced,ite_eq_right ne] at paid
    have size:=Evict.bound s.desk s.mark (s.desk.indexedFork i j)
    rw [paid _ _ hit];dsimp only [C];omega

theorem edit (h : Station sc u s w) (selected : s.next=some z)
    (paid : Priced s w (w.next s) D E) : Single s z D E := by
  unfold Frontline.next at selected
  unfold Books.next at paid
  cases e : s.desk.meet with
  | none =>
    rw [e] at selected paid
    cases t : s.desk.discover with
    | none => rw [t] at selected;contradiction
    | some pair =>
      obtain ⟨i,j⟩:=pair
      rw [t] at selected
      change some (s.rising i j)=some z at selected
      rw [←Option.some.inj selected]
      refine ⟨_,_,rise s i j,?_⟩
      change Priced s w w D E at paid
      simp only [Priced,ite_true] at paid
      rw [paid];simp
  | some pair =>
    obtain ⟨i,j⟩:=pair
    rw [e] at selected paid
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at selected
      subst z
      exact join h e same (s.desk.fresh _) paid
    simp [same] at selected

#print axioms edit
#print axioms join
end WordField
