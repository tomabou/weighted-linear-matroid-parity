import ForestPreparedTick

/-!
The ledger may hand out monotone physical names instead of the
reference least upper bound. These paired names need only be fresh
on the live shelf. Neither the classifier nor the tight probes depend
on the choice of raw dummy numbers.
-/
namespace ForestLine.Executable.Frontline
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {R F P : Type} {s : Frontline F P} {i j t b : Nat}
  [Field F] [IntModule P] [LE P] [DecidableEq F] [DecidableEq P]
  {sc : Scalars P} {A : R → Nat → F} {rs : List R} {xs : List Nat}

def fuseAt (s : Frontline F P) (i j t b : Nat) : Frontline F P :=
  let c := s.desk.indexedFork i j
  let e := s.desk.route s.mark c
  ⟨e.apply s.desk c t b,e.next s.desk c b s.mark,s.pool⟩

omit [DecidableEq F] [DecidableEq P] in
theorem sameFuse (s : Frontline F P) (i j : Nat) :
    s.fuseAt i j s.desk.vacant (s.desk.vacant+1) = s.joining i j := rfl

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Ready.fuseAt (v : s.Ready sc A rs xs) (h : s.desk.meet = some (i,j))
    (same : s.desk.ancestorAt i = s.desk.ancestorAt j)
    (fresh : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    let z := s.fuseAt i j t b
    z.Ready sc A rs xs ∧ z.desk.meet = none ∧ z.desk.quota < s.desk.quota ∧
      z.desk.stock < s.desk.stock := by
  let c := s.desk.indexedFork i j
  let e := s.desk.route s.mark c
  have f := v.live.forkRead h same
  have ok := v.live.routed v.active h f
  obtain ⟨live,side,no,drop⟩ := ok.applied v.live v.side h f fresh
  have q : (s.fuseAt i j t b).desk.waiting ⊆ s.desk.waiting :=
    Desk.waitingLocal (e:=e) fresh
  have small : (s.fuseAt i j t b).desk.waiting.length ≤ s.desk.waiting.length :=
    ParityForecast.distinct_cost (Desk.compactNd _) q
  refine ⟨⟨live,side,ok.grounded v.live v.side v.table fresh,
    v.active.applied v.live f fresh rfl ok,v.rest.applied (e:=e) v.live f fresh⟩,no,drop,?_⟩
  change (s.fuseAt i j t b).desk.meet = none at no
  rw [Desk.stock,Desk.stock,h,no]
  simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte]
  omega

theorem Armed.fuseAt (v : s.Armed sc A rs xs) (h : s.desk.meet = some (i,j))
    (same : s.desk.ancestorAt i = s.desk.ancestorAt j)
    (fresh : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    (s.fuseAt i j t b).Armed sc A rs xs :=
  ⟨(v.ready.fuseAt h same fresh).1,v.quiet.applied
    (response:=s.desk.route s.mark (s.desk.indexedFork i j)) v.ready.rest fresh⟩

theorem Armed.rose (v : s.Armed sc A rs xs)
    (no : s.desk.meet = none) (yes : s.desk.discover = some (i,j)) :
    (s.rising i j).Armed sc A rs xs ∧ (s.rising i j).desk.stock < s.desk.stock := by
  obtain ⟨_,_,idle,_,hit⟩ := v.ready.live.discovered yes
  exact ⟨⟨(v.ready.rose no yes).1,v.quiet.woken v.ready.rest _ _ _⟩,
    s.desk.stockWake (s.pool j) i j (Shelf.places v.ready.live.sparse hit).2 idle⟩

#print axioms sameFuse
#print axioms Ready.fuseAt
#print axioms Armed.fuseAt
#print axioms Armed.rose
end ForestLine.Executable.Frontline
