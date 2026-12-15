import WordFieldPaintPlan
import WordFieldOrdinary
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
namespace Gate
open ForestLine (Touch)
open ParityUnits
open PortChart.Exit.Chronicle (Priced reward)
open PortLedger (Record)
open ForestLine.Executable.Desk (Response)
variable {t : Nat} {C : Cutout} {D E : Record}

def Can (s z : Frontline F P) (q : Plan) := q=.idle ∨ (Safe s z (spec q) ∧ Painter.Can s z q)
def One (s z : Frontline F P) (D E : Record) :=
  ∃ p ds, Change s z p ds ∧ Can s z p ∧ (∀ l∈ds,live s l) ∧ 2*ds.length+reward D≤reward E

theorem projection (v : s.desk.LiveState sc) (o : s.desk.Oriented)
    (hit : Touch s.desk.shelf.M r d) :
    Can s z (.project (s.desk.s.g.pos d) d r i) := by
  refine .inr ⟨?_,Painter.projection _ _ _ _ _ _⟩
  rcases hit with e|e
  · rw [o.2 d (v.sparse.2 _ _ e).2]
    exact ⟨e,fun h=>by contradiction⟩
  rw [o.1 d (v.sparse.2 _ _ e).1]
  exact ⟨e,fun h=>by contradiction⟩

theorem attachment (v : s.desk.Unsealed sc)
    (fork : Fork v.family i j C)
    (fr : s.desk.shelf.Fresh (s.desk.tag C t d)) (pl : s.desk.s.Plan C t d) :
    Can s (latch s C t d) (birth s.desk.shelf (s.desk.tag C t d)) := by
  let tag:=s.desk.tag C t d
  unfold birth
  cases e : (s.desk.tag C t d).stem with
  | none => exact .inl rfl
  | some p =>
    have lead := (v.oldStem rfl fork e).2.2
    have hit : Touch s.desk.shelf.M p tag.gate := lead
    have mt : live (latch s C t d) tag.tip := Shelf.axisRead.mpr (.inr ⟨by
      rw [e];simp,.inl rfl⟩)
    have md : live (latch s C t d) tag.bud := Shelf.axisRead.mpr (.inr ⟨by
      rw [e];simp,.inr rfl⟩)
    dsimp only
    split
    next m =>
      have nz:=hit.resolve_right (fun q=>(List.pairwise_append.mp (show (s.desk.shelf.rows++s.desk.shelf.cols).Pairwise (·≠·) from v.sparse.1)).2.2 _ m _ (v.sparse.2 _ _ q).2 rfl)
      exact .inr ⟨⟨nz,fun _=>⟨mt,md⟩⟩,Painter.attach fr pl _ _ _ _ _⟩
    next m =>
      have nz:=hit.resolve_left (fun q=>m (v.sparse.2 _ _ q).1)
      exact .inr ⟨⟨nz,fun _=>⟨md,mt⟩⟩,Painter.attach fr pl _ _ _ _ _⟩
theorem liveDonors (w : Books P) (h : Escrow sc u s.desk s.mark w) (C : Cutout) :
    ∀ l∈Evict.donors s.desk s.mark C,live s l := by
  intro l m
  obtain ⟨i,_,e⟩:=List.mem_filterMap.mp m
  exact (h.marks _ _ e).1

theorem oneJoin (h : Station sc u s w) (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d))
    (paid : Priced s w (w.fuse s i j t d) D E) : One s (s.fuseAt i j t d) D E := by
  let C := s.desk.indexedFork i j
  have v:=h.armed.ready.live
  have fork:=v.forkRead hit same
  obtain ⟨r,stem⟩:=h.plain.normal v fork (v.found hit).2.2
  have plan:=v.book.plan (b:=v.family) rfl rfl fork (v.free fr)
  change Priced s w (w.respond s.desk C t d (s.desk.route s.mark C)) D E at paid
  change One s ⟨(s.desk.route s.mark C).apply s.desk C t d,
    (s.desk.route s.mark C).next s.desk C d s.mark,s.pool⟩ D E
  have ok:=v.routed h.armed.ready.active hit fork
  cases e : s.desk.route s.mark C with
  | swing l k =>
    rw [e] at ok
    have contact : Touch s.desk.shelf.M k l:=by cases ok with | swing _ a _ => exact a
    refine ⟨_,_,swing s l k,projection v h.armed.ready.side contact,by simp,?_⟩
    rw [e] at paid
    change Priced s w w D E at paid
    simp only [Priced,ite_true] at paid
    rw [paid];simp
  | scrub l k =>
    rw [e] at ok
    have direct : s.desk.Direct l k:=by cases ok with | scrub p _ => exact p
    refine ⟨_,_,scrub s l k,projection v h.armed.ready.side (v.links _ _ direct.plus direct.parent),by simp,?_⟩
    rw [e] at paid
    change Priced s w w D E at paid
    simp only [Priced,ite_true] at paid
    rw [paid];simp
  | fuse =>
    refine ⟨_,_,latchStep v.sparse fr plan,attachment v.unsealed fork fr plan,liveDonors (s:=s) w h.escrow _,?_⟩
    rw [e] at paid
    change Priced s w (w.folder s.desk C t d) D E at paid
    have ne : (w.folder s.desk C t d).cs≠w.cs := by
      rw [Books.folder,show s.desk.s.before C=some r from stem]
      simp [Books.attach]
    rw [Priced,ite_eq_right ne] at paid
    have size:=Evict.bound s.desk s.mark (s.desk.indexedFork i j)
    rw [paid _ _ hit];dsimp only [C];omega

theorem oneEdit (h : Station sc u s w) (selected : s.next=some z)
    (paid : Priced s w (w.next s) D E) : One s z D E := by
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
      refine ⟨_,_,rise s i j,.inl rfl,by simp,?_⟩
      change Priced s w w D E at paid
      simp only [Priced,ite_true] at paid
      rw [paid];simp
  | some pair =>
    obtain ⟨i,j⟩:=pair
    rw [e] at selected paid
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at selected
      subst z
      exact oneJoin h e same (s.desk.fresh _) paid
    simp [same] at selected


#print axioms oneJoin
#print axioms oneEdit
end Gate
end WordField
