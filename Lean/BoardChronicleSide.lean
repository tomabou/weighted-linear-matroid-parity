import BoardChronicleControl
namespace PortUnary
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)
local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}


variable {g:ParityGuard.Frame Nat Nat P} {U:Units g Nat} {xs ys :List Nat}
theorem endpoint (p:Way U a xs i) : i∈xs ∨ (xs=[]∧a=i) := by
  induction p with
  | last => exact .inr ⟨rfl,rfl⟩
  | next _ _ _ tail =>
    obtain m|⟨_,rfl⟩:=tail
    · exact .inl (List.mem_cons_of_mem _ m)
    exact .inl List.mem_cons_self

theorem previous (p:Way U a xs i) (pr:U.prev (g.block i)=some j) :
    (xs=[]∧a=i) ∨ (xs=[i]∧a=j) ∨ j∈xs := by
  induction p with
  | last => exact .inl ⟨rfl,rfl⟩
  | next _ e _ tail =>
    rcases tail pr with ⟨rfl,rfl⟩|⟨_,rfl⟩|m
    · exact .inr (.inl ⟨rfl,Option.some.inj (e.symm.trans pr)⟩)
    · exact .inr (.inr List.mem_cons_self)
    exact .inr (.inr (List.mem_cons_of_mem _ m))

theorem path (p:Way U a xs i) (q:Way U b ys j) (same:g.block a=g.block b)
    (ap:∀x∈xs,x∉ys)
    (up:∀x∈xs,U.depth (g.block a)<U.depth (g.block x))
    (pr:U.prev (g.block i)=some j) :
    xs=[i] ∧ ys=[] ∧ a=b := by
  have dep:=higher q
  rw [←same] at dep
  rcases previous p pr with ⟨_,e⟩|⟨e,f⟩|atJ
  · have lt:=(U.parent _ _ (finish p) pr).2
    rw [e] at dep
    omega
  · obtain ⟨m,n⟩:=dep.2 (by rw [f])
    exact ⟨e,m,f.trans n.symm⟩
  rcases endpoint q with m|⟨_,eq⟩
  · exact False.elim (ap _ atJ m)
  have lt:=up _ atJ
  rw [eq] at same
  rw [same] at lt
  exact False.elim (Nat.lt_irrefl _ lt)

theorem unaryIff (f:ForestLine.Executable.Fork U i j c) :
    (c.keys g.block).length=1 ↔ U.prev (g.block i)=some j ∨ U.prev (g.block j)=some i := by
  constructor
  · intro one
    rcases f.unaryEnds one with ⟨e,p⟩ | ⟨e,p⟩
    · exact .inl (e ▸ p)
    exact .inr (e ▸ p)
  have nd:=f.unique
  rw [List.map_append,List.map_reverse,List.nodup_append] at nd
  have apart (x:Nat) (m:x∈c.xs) (n:x∈c.ys):False :=
    nd.2.2 _ (List.mem_map.mpr ⟨x,m,rfl⟩) _
      (List.mem_reverse.mpr (List.mem_map.mpr ⟨x,n,rfl⟩)) rfl
  intro p
  rw [f.size]
  rcases p with left|right
  · obtain ⟨a,b,e⟩:=path f.left f.right f.share apart
      (fun x m=>f.above _ (List.mem_map.mpr ⟨x,List.mem_append_left _ m,rfl⟩)) left
    simp [a,b,e]
  obtain ⟨a,b,e⟩:=path f.right f.left f.share.symm (fun x n m=>apart x m n)
    (fun x m=>f.share ▸ f.above _ (List.mem_map.mpr
      ⟨x,List.mem_append_right _ (List.mem_reverse.mpr m),rfl⟩)) right
  simp [a,b,e]

theorem rowFirst (v:m.LiveState sc) (hit:m.meet=some (i,j)) :
    j∈m.shelf.rows ∧ i∈m.shelf.cols := by
  obtain ⟨⟨o,mi,mj⟩,eq,edge⟩:=v.found hit
  suffices row:j∈m.shelf.rows by
    rcases edge with pos|pos
    · exact False.elim (ForestLine.Executable.Shelf.noCross v.sparse row (v.sparse.2 _ _ pos).2)
    exact ⟨row,(v.sparse.2 _ _ pos).2⟩
  apply Classical.byContradiction
  intro neg
  have row:i∈m.shelf.rows:=by
    rcases edge with pos|pos
    · exact (v.sparse.2 _ _ pos).1
    exact False.elim (neg (v.sparse.2 _ _ pos).1)
  have key:-m.s.g.h i=m.s.g.h j := by grind only
  have got := (covered v.injectivePrice [] m.shelf.axes (by simp)).2 j (v.live mj) mj
  have chosen:m.pick i=some (j,i):=by
    have ne:=Ne.symm o
    simp [Desk.pick,Desk.sender,key,got,ne]
  let R:=(m.shelf.rows.filter (fun z=>decide (m.s.g.role z=.plus))).filterMap m.pick
  have first:R.find? m.test ≠ none:=by
    intro e
    exact (List.find?_eq_none.mp e) _ (List.mem_filterMap.mpr
      ⟨i,List.mem_filter.mpr ⟨row,decide_eq_true mi⟩,chosen⟩)
      ((Desk.contact v.sparse).mpr edge.symm)
  unfold Desk.meet Desk.probe Desk.queries Desk.domain ForestLine.Executable.Shelf.axes at hit
  rw [List.filter_append,List.filterMap_append,List.find?_append] at hit
  cases occ:R.find? m.test with
  | none => exact first occ
  | some y =>
    have hh : y=(i,j):=by
      unfold R at occ
      rw [occ] at hit
      exact Option.some.inj hit
    rw [hh] at occ
    obtain ⟨x,hx,read⟩:=List.mem_filterMap.mp (List.mem_of_find?_eq_some occ)
    have nm:= (List.mem_filter.mp hx).1
    cases h:m.sender x with
    | none => simp [Desk.pick,h] at read
    | some z =>
      by_cases e:m.s.g.block z=m.s.g.block x
      · simp [Desk.pick,h,e] at read
      simp [Desk.pick,h,e] at read
      exact neg (read.2 ▸ nm)

#print axioms unaryIff
#print axioms rowFirst
end PortUnary
