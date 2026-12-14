import ParityTerminationArm
import ParityDial
import ParityClipHistory

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Read label certificates on actual panels. Both price updates are the
ones produced by the weighted selection procedure. Only intervening
edits and incidence information are supplied for the watched path.
-/
namespace ParityTerminationWatch
open Lean.Grind ParityGuard ParityCode ParityExplore ParityDial ParityTermination
  ParityProgressRun ParityProgressEdit ParityBud ParityPad ParityPeelPass
  ParityGateSum ParityFixDual ParityNonzero ParityTerminationArm
  ParitySenderTrack ParityCollision
variable {F P Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {u : Input F P} {p p' : Panel F Q} {d d' : Settings Q}
  {v : Nat} {xs ys : List Nat}

/-- Static placement of the single generated arm, with the missing
dummy pairs in innermost-first forcing order. No matching supplied. -/
structure Placement (u : Input F P) (p : Panel F Q) (d : Settings Q)
    (v : Nat) (xs ys : List Nat) (ps : List (Gate Nat)) : Prop where
  rows : xs ⊆ X p
  cols : ys ⊆ Y p
  all : (v::(xs++ys)).Perm (((ends (lines u)).filter (fun i => decide (i ∈ run p.atlas v))) ++
    ends (d.ds.map d.t))
  missed : (xs++ys).Perm (ends (wires ps) ++ (run p.atlas v).erase v)
  ordered : ps.Pairwise Before
  active : ∀ e ∈ ps, e.row ∈ X p ∧ e.col ∈ Y p
  geom : ∀ e ∈ ps, ParityFixDual.Shape p.dual.S p.dual.cs e
  safe : ∀ e ∈ ps, Secure p.M e
  pair : ∀ e ∈ ps, sep p.dual.S p.dual.q p.dual.cs e.row e.col =
    p.dual.h e.row + p.dual.h e.col
  exterior : ∀ e ∈ ps, ∀ i ∈ (run p.atlas v).erase v, ¬inside e i

variable {ps : List (Gate Nat)}

theorem support (h : Valid u p) (pl : Placement u p d v xs ys ps) :
    ParityAugment.Realizes (edge p.M (X p) (Y p)) p.M xs ys := by
  have l (i) (hi : i ∈ xs++ys) : i ∈ X p ↔ i ∈ xs :=
    ⟨fun e => (List.mem_append.mp hi).resolve_right (fun f => dis h _ e (pl.cols f)),
      fun e => pl.rows e⟩
  have r (i) (hi : i ∈ xs++ys) : i ∈ Y p ↔ i ∈ ys :=
    ⟨fun e => (List.mem_append.mp hi).resolve_left (fun f => dis h _ (pl.rows f) e),
      fun e => pl.cols e⟩
  intro i hi j hj
  unfold edge
  rw [l _ hi,l _ hj,r _ hi,r _ hj]

variable [DecidableEq F] [DecidableEq Q] [DecidableLE Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {r : Setup u p d} {r' : Setup u p' d'} {x x' : Q}

omit [DecidableEq F] [DecidableEq Q] [DecidableLE Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem distinct (h : Valid u p) (r : Setup u p d)
    (pl : Placement u p d v xs ys ps) : (xs++ys).Nodup := by
  have nd : (p.B++p.N++ends (d.ds.map d.t)).Nodup := by
    have m := (ParityLayout.grouping _ _ _ _).nodup_iff.mp h.nd
    rw [r.rows,r.cols] at m
    exact ((ParityLayout.split_dummy _).append_left _).nodup_iff.mp m
  have both := List.nodup_append.mp nd
  have base := h.part.nodup_iff.mpr both.1
  have short : (v::(xs++ys)).Nodup := by
    apply pl.all.nodup_iff.mpr
    refine List.nodup_append.mpr ⟨base.filter _,both.2.1,?_⟩
    exact fun i hi => both.2.2 i (h.part.mem_iff.mp (List.mem_filter.mp hi).1)
  exact (List.nodup_cons.mp short).2

omit [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem padded (h : Valid u p) (miss : meet p = none) (send : p.g.role v = .plus)
    (pl : Placement u p d v xs ys ps) : ParityConnectPad.Padded p.dual (xs++ys) := by
  have no := (ParitySenderScan.missed p.atlas p.dual (dis h) h.live).mp miss
  obtain ⟨nd,hv,uniq⟩ := generated_hole send h.loc no
  exact ⟨_,ps,.removed hv uniq (fun i => nd.mem_erase_iff.trans and_comm),pl.missed,
    pl.ordered,pl.active,pl.geom,pl.safe,pl.pair,pl.exterior⟩


variable {b c e : Board Nat Nat F Q} {es : List (Option Role)} {f : Role}

omit [DecidableEq F] [DecidableEq Q] [DecidableLE Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem push (h : History (lines u) p.B p.dual.S d.t v b c es)
    (a : Event (lines u) p.B p.dual.S d.t v c e none) :
    History (lines u) p.B p.dual.S d.t v b e (es++[none]) := by
  induction h with
  | empty => exact .next a (.empty _)
  | next h _ ih => exact .next h (ih a)

omit [DecidableEq F] [DecidableEq Q] [DecidableLE Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem last_shift (h : History (lines u) p.B p.dual.S d.t v b c es)
    (a : History (lines u) p.B p.dual.S d.t v c e [none,some f]) :
    ∃ b' us zs h' q' δ',
      History (lines u) p.B p.dual.S d.t v b b' (es++[none]) ∧
      Shift (lines u) p.B p.dual.S d.t v b' us zs h' q' δ' f := by
  cases a with
  | next h₁ rest =>
    cases rest with
    | next h₂ tail =>
      cases h₂ with
      | dual test => exact ⟨_,_,_,_,_,_,push h h₁,test⟩

def post (r : Setup u p d) (x : Q) (xs ys : List Nat) : Board Nat Nat F Q :=
  ⟨xs,ys,d.ds,p.dual.cs,nextMatrix p d x,r.ray.vert x,r.ray.cut x⟩

def pre (p : Panel F Q) (d : Settings Q) (xs ys : List Nat) : Board Nat Nat F Q :=
  ⟨xs,ys,d.ds,p.dual.cs,p.M,p.dual.h,p.dual.q⟩

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem dial (a : Fired r x) (v : Nat) (xs ys : List Nat) :
    History (lines u) p.B p.dual.S d.t v (pre p d xs ys) (post r x xs ys)
      [none,some (d.velocity v)] := by
  unfold pre post
  rw [r.cuts]
  exact a.edits _ _ _

variable {ys' xs' : List Nat}

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem read (a : Fired r x) (b : Fired r' x') (h : Valid u p)
    (base : p'.B = p.B) (sets : p'.dual.S = p.dual.S) (slots : d'.t = d.t)
    (src : Sources p.units p.B (lines u))
    (miss : meet p = none) (send : p.g.role v = .plus)
    (pl : Placement u p d v xs ys ps)
    (edits : History (lines u) p.B p.dual.S d.t v (post r x xs ys) (pre p' d' xs' ys') es) :
    Watch (P:=Q) (lines u) p.B p.dual.S d.t p.M (nextMatrix p d x) v (d'.velocity v) := by
  have after := dial b v xs' ys'
  rw [sets,base,slots] at after
  obtain ⟨_,_,_,_,_,_,middle,test⟩ := last_shift edits after
  have nd := distinct h r pl
  have m := ParityConnectPad.interior p.dual nd (dis h) (padded h miss send pl)
  exact .follow p.dual rfl (segment send h.real src) pl.all (support h pl) nd m
    (dial a _ _ _) middle test


variable {s s' : Snapshot Nat Nat}

/-- The final frame classifies the grafts. Its height projection is
replaced on hidden vertices, where the physical velocity may differ. -/
def mask (p p' : Panel F Q) (x : Q) : Frame Nat Nat Q :=
  {p'.g with h := (advance p.g x).h}

structure Flat (p p' : Panel F Q) (d : Settings Q) (x : Q)
    (s s' : Snapshot Nat Nat) : Prop where
  blocks : p'.g.block = p.g.block
  axes : p'.g.pos = p.g.pos
  exposed : ∀ i ∈ p.pts, p'.g.h i = (advance p.g x).h i
  old : ∀ i j, p.M i j ≠ 0 → Outside p.g i j → i ∈ p.pts ∧ j ∈ p.pts
  labels : ∃ fx, Labels fx s p.g ∧ Labels fx s' p'.g
  run : ParityClipGraft.Batches (mask p p' x) d.buds p.pts
    (sep p'.dual.S p'.dual.q p'.dual.cs) p'.dual.h (nextMatrix p d x) p'.M

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem front (r : Setup u p d) (flat : Flat p p' d x s s') :
    ParityClipGraft.Front p.g p.pts p.M := by
  intro i j h
  obtain ⟨_,_,a,b⟩ := r.geom.support i j h
  exact ⟨a,b,flat.old _ _ h⟩

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem prices (val : Valid u p') (flat : Flat p p' d x s s') :
    ParityClipGraft.Prices (mask p p' x) p.pts p'.dual.S p'.dual.cs p'.dual.h p'.dual.q := by
  refine ⟨fun i hi => (flat.exposed i hi).symm.trans (congrFun val.initial i),?_⟩
  intro i _ j _ out k hk si
  exact Bool.eq_false_iff.mpr (fun sj => out (val.confined k hk i j si sj))

theorem quiet (r : Setup u p d) (val : Valid u p') (m : meet p' = none)
    (n : discover p' = none) (flat : Flat p p' d x s s') :
    Unchanged s s' p.g d.buds p.pts (nextMatrix p d x) x := by
  have hz := front r flat
  have old := ParityClipGraft.clipped hz d.buds (x+x)
  have new : ParityClipGraft.Front (mask p p' x) p.pts (nextMatrix p d x) := by
    unfold ParityClipGraft.Front Outside
    simp only [mask,flat.blocks,flat.axes]
    exact old
  have px := prices val flat
  obtain ⟨gs,actions,eq⟩ := ParityClipGraft.replay px new flat.run
  obtain ⟨fx,before,after⟩ := flat.labels
  refine ⟨mask p p' x,fx,gs,flat.blocks,flat.axes,rfl,before,after,actions,?_⟩
  have final := ParityClipGraft.keep_front new actions
  intro i j out conv tight
  by_cases nz : ParityProjection.runAll (nextMatrix p d x) gs i j = 0
  · exact nz
  obtain ⟨hi,hj⟩ := (final i j nz).2.2 out
  rw [eq]
  apply ParityExplore.closed val m n i j out conv
  rw [flat.exposed i hi,flat.exposed j hj]
  exact tight

theorem liftEdits {w z : Nat → Role → Prop} {ds js : List Nat}
    (h : ∀ i k, w i k → z i k) (e : Edit w s s' ds js) : Edit z s s' ds js := by
  induction e with
  | shuffle a b => exact .shuffle a b
  | line l r => exact .line (fun e => h _ _ (l e)) (fun e => h _ _ (r e))
  | normal x d => exact .normal (fun e => h _ _ (x e)) (fun a b => h _ _ (d a b))
  | expose k => exact .expose k
  | wrap j leaf => exact .wrap j leaf
  | merge j many => exact .merge j many
  | trans _ _ l r => exact .trans l r

def Request (r : Setup u p d) (_ : Setup u p' d') (x : Q) (v : Nat) (k : Role) :=
  k = d'.velocity v ∧ p.g.role v = .plus ∧
  ∃ xs ys ps xs' ys' es, Placement u p d v xs ys ps ∧
    History (lines u) p.B p.dual.S d.t v (post r x xs ys) (pre p' d' xs' ys') es

structure Between (r : Setup u p d) (r' : Setup u p' d') (x : Q)
    (s s' : Snapshot Nat Nat) : Prop where
  old : Valid u p
  new : Valid u p'
  base : p'.B = p.B
  sets : p'.dual.S = p.dual.S
  slots : d'.t = d.t
  sources : Sources p.units p.B (lines u)
  miss : meet p = none
  miss' : meet p' = none
  idle' : discover p' = none
  changes : ∃ (gone added neg : List Nat),
    Edit (Request r r' x) s s' gone added ∧
    d.caps = neg.map p.dual.q ∧
    (∀ j ∈ neg, ∃ z w, Entry.normal j z w .minus ∈ s.active) ∧
    (∀ j ∈ neg, r.ray.cut x j = p.dual.q j - x) ∧
    (∀ j ∈ neg, r.ray.cut x j = 0 → j ∈ gone) ∧
    (gone = [] → added = [] → Flat p p' d x s s')

theorem step (a : Fired r x) (b : Fired r' x') (m : Between r r' x s s') :
    Step (lines u) p.B p.dual.S d.t p.M p.g d.buds p.pts d.caps x s s' := by
  obtain ⟨ds,js,neg,e,eq,list,rate,drop,stable⟩ := m.changes
  refine ⟨ds,js,neg,p.dual.q,liftEdits ?_ e,eq,list,?_,?_⟩
  · rintro i k ⟨rfl,send,xs,ys,ps,xs',ys',es,pl,h⟩
    exact read a b m.old m.base m.sets m.slots m.sources m.miss send pl h
  · exact fun j hj h => drop _ hj ((rate _ hj).trans h)
  · exact fun a b => quiet r m.new m.miss' m.idle' (stable a b)

#print axioms support
#print axioms distinct
#print axioms padded
#print axioms push
#print axioms last_shift
#print axioms dial
#print axioms read
#print axioms front
#print axioms prices
#print axioms quiet
#print axioms liftEdits
#print axioms step
end ParityTerminationWatch
