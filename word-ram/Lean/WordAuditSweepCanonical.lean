import WordAuditSweepCommute
namespace WordAudit.Canonical
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open ParityProjection (perform turn)
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {s y z:Frontline F P} {w:Books P}
  {i j r d k h top:Nat} {name:Nat→Nat} {xs ys zs:List Nat}

def fold (s:Frontline F P):List Nat→Matrix F→Matrix F
  | [],M=>M
  | i::xs,M=>fold s xs (step s i M)

theorem push (a:Station sc u s w)
    (p:∀j∈xs,before s i j) (q:∀j∈xs,before s j i) (M:Matrix F):
    fold s (xs++i::ys) M=fold s (xs++ys) (step s i M):=by
  induction xs generalizing M with
  | nil=>rfl
  | cons j xs ih=>
    rw [List.cons_append,List.cons_append,fold,fold,commute a (p j List.mem_cons_self) (q j List.mem_cons_self)]
    exact ih (fun j m=>p j (List.mem_cons_of_mem _ m))
      (fun j m=>q j (List.mem_cons_of_mem _ m)) _

theorem agree (a:Station sc u s w)
    (p:xs.Pairwise (before s)) (q:ys.Pairwise (before s)) (perm:xs.Perm ys) (M:Matrix F):
    fold s xs M=fold s ys M:=by
  induction xs generalizing ys M with
  | nil=>rw [List.Perm.nil_eq perm]
  | cons i xs ih=>
    obtain ⟨l,t,rfl⟩:=List.append_of_mem (perm.subset List.mem_cons_self)
    have eq:xs.Perm (l++t):=(perm.trans List.perm_middle).cons_inv
    obtain ⟨first,rest⟩:=List.pairwise_cons.mp p
    obtain ⟨sl,sr,m⟩:=List.pairwise_append.mp q
    have pred:∀j∈l,before s i j:=fun j hj=>first j (eq.symm.subset (List.mem_append_left _ hj))
    have post:∀j∈l,before s j i:=fun j hj=>m j hj _ List.mem_cons_self
    have ok: (l++t).Pairwise (before s):=List.pairwise_append.mpr
      ⟨sl,(List.pairwise_cons.mp sr).2,fun j hj k hk=>m j hj k (List.mem_cons_of_mem _ hk)⟩
    rw [fold,push a pred post]
    exact ih rest ok eq _

theorem stageVisit (v:Visit sc u w s i z):
    z.desk.shelf.M=step s i s.desk.shelf.M:=by
  cases v with
  | skip _ _ clean=>
    unfold step
    cases e:stage _ i with
    | none=>rfl
    | some r=>exact (inactive clean (stageEq.mp e).1).symm
  | edit station p key=>
    unfold step
    rw [issued p station.armed.ready.live station.armed.ready.side key]
    rfl

theorem staticFold (v:Visit sc u w s i y) (xs:List Nat) (M:Matrix F):
    fold y xs M=fold s xs M:=by
  have eq:step y=step s:=by cases v <;> rfl
  induction xs generalizing M with
  | nil=>rfl
  | cons j xs ih=>rw [fold,fold,eq,ih]

theorem realization (p:Pass sc u w s xs z):
    z.desk.shelf.M=fold s xs s.desk.shelf.M:=by
  induction p with
  | stop=>rfl
  | more v _ ih=>rw [ih,staticFold v,stageVisit v,fold]

theorem topology (a:Station sc u s w):(order s).Pairwise (before s):=by
  refine (scheduling s).1.imp ?_
  intro i j e k
  have g:=(stageEq.mp k).1
  exact Nat.not_lt_of_ge e (a.armed.ready.live.book.parent _ _ g.1 g.2.1).2.1

theorem canonical (a:Station sc u s w) (q:s.desk.s.Calm s.desk.shelf.M)
    (p:xs.Pairwise (before s)) (perm:xs.Perm s.desk.shelf.axes):
    (scan s xs).desk.shelf.M=(sweep s).desk.shelf.M:=by
  rw [realization (pass a q xs),sweep,realization (pass a q (order s))]
  exact agree a p (topology a) (perm.trans (scheduling s).2.symm) _

#print axioms canonical
end WordAudit.Canonical
