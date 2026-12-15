import BoardThread
/-!
The debit is precisely the number of newly idle children, not the
number of coordinates of the retired region. The two arrays in the
permutation below are proof ledgers, not runtime list-compaction calls.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape BoardWalk
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

namespace Log

def children (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (q : Tiles) :=
  let center := s.desk.s.g.block (bud b.w k)
  let openArea := (retired b k m).w.panel.filter (fun i => decide (s.desk.s.g.block i = center))
  Desk.compact (openArea.map (fun i => s.offset + q.key i))

def remaining (s : Log F P) (b : RebuildLive.State F (Lex P)) (k : Nat)
    (m : k ∈ b.w.keys) (q : Tiles) (xs : Legs) :=
  (s.children b k m q).filter fun l => decide (l ∉ (keys q.key xs).map (s.offset+·))

omit [IntModule P] [LE P] in
theorem enters : u ∈ s.remaining b k m q xs ↔
    (∃ i ∈ (retired b k m).w.panel, s.desk.s.g.block i = s.desk.s.g.block (bud b.w k) ∧
      s.offset+q.key i = u) ∧ ∀ l ∈ keys q.key xs, u ≠ s.offset+l := by
  simp only [remaining,children,List.mem_filter,Desk.compactEq,List.mem_map,decide_eq_true_eq]
  grind only

omit [IntModule P] [LE P] in
theorem separate : (s.desk.waiting ++ s.remaining b k m q xs).Nodup := by
  refine List.nodup_append.mpr ⟨Desk.compactNd _,List.filter_sublist.nodup (Desk.compactNd _),?_⟩
  intro x old y new eq
  obtain ⟨i,mi,_,key⟩ := Desk.waitingEq.mp old
  obtain ⟨⟨j,_,_,value⟩,_⟩ := enters.mp new
  exact smallerBlock _ mi (key.trans (eq.trans value.symm))

end Log

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
include a

theorem axes :
    (s.openArm b k m δ q pool r p xs).desk.shelf.axes.Perm (retired b k m).w.panel := by
  rw [(table (s:=s) (b:=b) (k:=k) (m:=m) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).1]
  exact RebuildRep.concat (s:=retired b k m) a.part

theorem displays : Displays (s.openArm b k m δ q pool r p xs) (retired b k m) := by
  obtain ⟨sh,_,fee,_⟩ := table (s:=s) (b:=b) (k:=k) (m:=m) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)
  refine ⟨axes (xs:=xs) (q:=q) (pool:=pool) (p:=p) a,by rw [sh];rfl,?_,by rw [sh];exact List.Perm.refl _,
    by rw [sh];exact List.Perm.refl _⟩
  intro i hi
  rw [fee]
  exact (a.map (insidePanel a.br.toExt hi)).trans (BoardHeight.extend a.br hi)

include h lay

theorem counts :
    let z := s.openArm b k m δ q pool r p xs
    z.desk.waiting.Perm (s.desk.waiting ++ s.remaining b k m q xs) := by
  let u := s.spread b k m δ q p xs.length
  let z := s.openArm b k m δ q pool r p xs
  have loc : u.Within q s.offset xs := (a.named lay).ofRoute lay.layout h.route
  have ax := axes (xs:=xs) (q:=q) (pool:=pool) (p:=p) a
  have old : ∀ i ∈ u.desk.shelf.axes, i ∈ s.desk.shelf.axes :=
    fun i mi => a.chart.axes.mem_iff.mpr (insidePanel a.br.toExt
      ((a.axes (e:=e) (p:=p)).mem_iff.mp mi))
  apply ParityInvariantTriangle.equal (Desk.compactNd _) Log.separate
  intro w
  rw [List.mem_append]
  constructor
  · intro live
    obtain ⟨mz,away⟩ := Log.waiting (pool:=pool) (r:=r) loc w live
    obtain ⟨i,mi,idle,key⟩ := Desk.waitingEq.mp mz
    rw [Log.splitKey] at key
    rw [Log.splitRole] at idle
    split at key
    next same =>
      exact .inr (Log.enters.mpr ⟨⟨i,(a.axes (e:=e) (p:=p)).mem_iff.mp mi,same,key⟩,away⟩)
    next ne =>
      rw [ite_eq_right ne] at idle
      exact .inl (Desk.waitingEq.mpr ⟨i,old _ mi,idle,key⟩)
  rintro (before|new)
  · obtain ⟨i,mi,idle,key⟩ := Desk.waitingEq.mp before
    have ne : s.desk.s.g.block i ≠ s.desk.s.g.block (bud b.w k) :=
      fun e => a.old.idle i mi idle _ ((a.neg.single _).mpr rfl).1 e.symm
    have ext := h.exterior a lay mi ne
    exact Desk.waitingEq.mpr ⟨i,ax.mem_iff.mpr (a.oldOut ne (a.chart.axes.mem_iff.mp mi)),
      ext.2.1.trans idle,ext.1.trans key⟩
  obtain ⟨⟨i,mi,same,key⟩,away⟩ := Log.enters.mp new
  have before : u.desk.s.g.block i = w := by rw [Log.splitKey,ite_eq_left same,key]
  have f : u.Fixed z i := Log.fixed loc (fun l m eq => away _ m (before.symm.trans eq))
  exact Desk.waitingEq.mpr ⟨i,ax.mem_iff.mpr mi,f.role.trans (by rw [Log.splitRole,ite_eq_left same]),
    f.block.trans before⟩

theorem debit [DecidableEq F] [DecidableEq P] :
    (s.openArm b k m δ q pool r p xs).desk.stock ≤
      s.desk.stock + (2*(s.remaining b k m q xs).length + 1) :=
  Desk.released (fun _ m => List.mem_append.mp ((h.counts a lay).mem_iff.mp m))

#print axioms axes
#print axioms displays
#print axioms counts
#print axioms debit
end Thread
end BoardCalendar
