import PortCueGroupedRun

namespace PortCue
open Lean.Grind FiveStore
open PortChart.Exit.Sweeper
open ForestLine.Executable (Frontline)
open ParityCode ParityPrice
open FiveRoundsWork (Batch Visits)
open PortChart.Exit (Station Books)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {f : Frontline F P} {w : Books P}
  [Std.IsLinearOrder P] [OrderedAdd P]
  {N : Nat} {s z : Store F} {es : List Cue} {ds : List Nat}

def donorList (N : Nat) (f : Frontline F P) (es : List Cue) :=
  ((List.range N).filter (fun d=>es.any (fun e=>e.donor==d))).mergeSort (before f)

theorem donorRead (d : Nat) :
    d∈donorList N f es ↔ d<N ∧ ∃e∈es,e.donor=d := by
  unfold donorList
  rw [(List.mergeSort_perm _ _).mem_iff,List.mem_filter,List.mem_range,List.any_eq_true]
  simp only [beq_iff_eq]

theorem donorsOrdered (f : Frontline F P) (es : List Cue) (N : Nat)
    (legal : ∀ e∈es,e.Legal N) : CutOrder f es (donorList N f es) := by
  refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_range.filter _),
    fun _ m=> (donorRead _).mpr ⟨(legal _ m).1,_,m,rfl⟩,
    fun d m=>((donorRead d).mp m).2,?_⟩
  apply List.Pairwise.imp (fun v=>decide_eq_true_eq.mp v)
  apply List.pairwise_mergeSort
  · intro a b c x y
    exact decide_eq_true (Std.le_trans (decide_eq_true_eq.mp x) (decide_eq_true_eq.mp y))
  intro a b
  rcases Nat.le_total (lane f a) (lane f b) with x|y
  · simp [before,x]
  simp [before,y]

theorem actualMarks (h : Station sc u f w) {xs : List Nat}
    (m : e∈deck f xs) : f.mark (f.desk.s.g.block e.donor)=some e.donor := by
  obtain ⟨a,st⟩ := cardMem m
  have x := (stageEq.mp st).1.2.2
  have src : e.donor=f.desk.s.entry e.target := congrArg Cue.donor a
  rw [(geometry h m).1,src]
  exact x

theorem packetEntries (facts : Facts f es) (d : Nat) :
    flatten [packet d es]=owned d es := bucket facts.equiv d

theorem orderFlat (facts : Facts f es) (d : CutOrder f es ds) :
    (flatten (packets ds es)).Pairwise (fun a b=>lane f a.target≤lane f b.target) := by
  have localSort (d : Nat) : (owned d es).Pairwise (fun a b=>lane f a.target≤lane f b.target) :=
    facts.sorted.sublist List.filter_sublist
  have eq : ∀ds, flatten (packets ds es)=ds.flatMap (fun d=>owned d es) := by
    intro ds
    induction ds with
    | nil => rfl
    | cons x xs ih =>
      have z : flatten (packets (x::xs) es)=flatten [packet x es]++flatten (packets xs es) := by
        simp [flatten,packets]
      rw [z,packetEntries facts,ih,List.flatMap_cons]
  rw [eq]
  have part (ds : List Nat) (ord : ds.Pairwise (fun a b=>lane f a≤lane f b)) :
      (ds.flatMap (fun d=>owned d es)).Pairwise (fun a b=>lane f a.target≤lane f b.target) := by
    induction ds with
    | nil => exact .nil
    | cons x xs ih =>
      have ⟨p,q⟩ := List.pairwise_cons.mp ord
      rw [List.flatMap_cons,List.pairwise_append]
      refine ⟨localSort x,ih q,?_⟩
      intro a ha b hb
      obtain ⟨y,my,yb⟩ := List.mem_flatMap.mp hb
      have oa := inOwned.mp ha
      have ob := inOwned.mp yb
      have A := (facts.block _ oa.1).symm.trans (congrArg f.desk.s.g.block oa.2)
      have B := (facts.block _ ob.1).symm.trans (congrArg f.desk.s.g.block ob.2)
      unfold lane at *
      rw [A,B]
      exact p _ my
  exact part _ d.depth

theorem groupedExact (h : Station sc u f w) (play : Plays N s (deck f (order f)) z) :
    let es := deck f (order f)
    let ds := donorList N f es
    let bs := packets ds es
    Plays N s (flatten bs) z ∧
    FiveStore.run s (bs.map (opcode F))=some z ∧
    Visits N f.desk.s.g.block [] bs ∧ widthWords bs=es.length := by
  let es := deck f (order f)
  let ds := donorList N f es
  let bs := packets ds es
  have shape := facts h
  have ok := allLegal play
  have order := donorsOrdered f es N ok
  have p := flattenPerm order.distinct order.covered shape.equiv
  have sorted := orderFlat shape order
  have top : (flatten bs).Pairwise (fun a b=>b.target≠a.stem) := by
    apply List.Pairwise.imp_of_mem (l:=flatten bs) _ sorted
    intro a b ma _ earlier eq
    have dep := shape.up _ (p.mem_iff.mp ma)
    rw [←eq] at dep
    exact Std.not_lt_of_ge earlier dep
  have real := shuffle h p top play
  refine ⟨real,grouped real (groupBodies order),?_,?_⟩
  · apply groupVisits ok order shape.unique
    · intro e m eq
      exact (shape.roles _ m).1 (eq ▸ (shape.roles _ m).2)
    · exact fun e m=>(shape.block _ m).symm
    intro a ma b mb eq
    obtain ⟨x,mx,xa⟩ := order.real _ ma
    obtain ⟨y,my,yb⟩ := order.real _ mb
    have X := actualMarks h mx
    have Y := actualMarks h my
    rw [xa,eq] at X
    rw [yb] at Y
    exact Option.some.inj (X.symm.trans Y)
  have len (bs : List Batch) : (flatten bs).length=widthWords bs := by
    simp only [flatten,widthWords,List.length_flatMap,writes,List.length_map]
  exact (len bs).symm.trans p.length_eq

#print axioms groupedExact
end PortCue
