import ParityExplore
import ParityClip
import ParityFinite
import ParityTermination

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
One outer price update on the very panel that returned two misses.
Compute the step with the measured weighted-pivot search. In particular,
there is no supplied step, heap-minimum hypothesis, or full trial matrix.
-/
namespace ParityDial
open Lean.Grind ParityGuard ParityUnits ParitySenderTrack ParityBud ParityLayout
  ParityBridge ParityPad ParityCollision ParityCode ParityExplore ParityDefect
  ParityLocalMeter ParityLocalCut ParityLocalPivot ParityProgressNext
  ParityProgressRun ParityProgressStep ParityProjection ParityProgressWitness
variable {F P Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {p : Panel F Q}

structure Settings (Q : Type) where
  ds : List Nat
  us : List Nat
  zs : List Nat
  t : Nat → Nat × Nat
  caps : List Q
  buds : List Nat
  velocity : Nat → Role
  fee : Op Nat → Nat
  other : Lanes Q

structure Setup (u : Input F P) (p : Panel F Q) (d : Settings Q) where
  rows : p.D++p.U = dr (d.ds.map d.t)
  cols : p.E++p.W = dc (d.ds.map d.t)
  cuts : p.dual.cs = d.ds++d.us++d.zs
  buds : ∀ i ∈ d.buds, ∀ j ∈ d.buds, p.g.block i = p.g.block j → i = j
  orderedRows : ordered d.other
  ray : Ray (lines u) p.B p.dual.S d.t d.ds d.us d.zs p.g p.dual.h p.dual.q d.caps
    d.velocity p.M
  geom : ParityClip.Geometry ray d.buds p.pts (X p) (Y p)

variable (p) (d : Settings Q)

def job := build p.g p.M (axis p) d.buds p.pts (d.caps.map (fun c => c+c)) d.fee d.other
def logs := measured (job p d)
def delta (s : Scalars Q) := (logs p d).1.map s.half
def nextMatrix (x : Q) := clip p.g p.M d.buds p.pts (x+x)

def Measured (x : Q) :=
  let z := logs p d
  let cost := due (rows (job p d)).flatten z.1
  z.1 = some (x+x) ∧ ParityInvoiceCore.Doubles cost 1 (z.2.map (bill d.fee)) ∧
    (z.2.map (bill d.fee)).sum ≤ 1 + 4*cost ∧ 2^z.2.length ≤ max 2 (4*cost) ∧
    Short (positions (rows (job p d))) z.2

variable {p d}

structure Fired (r : Setup u p d) (x : Q) : Prop where
  pos : 0 < x
  time : First p.g (limit d.caps) (nextMatrix p d x) (x+x)
  rep : ∃ L, Represents (matrix u) u.rows p.B p.N (p.D++p.U) (p.E++p.W)
    (nextMatrix p d x) L
  edits : ∀ v l z, History (lines u) p.B p.dual.S d.t v
      ⟨l,z,d.ds,d.ds++d.us++d.zs,p.M,p.dual.h,p.dual.q⟩
      ⟨l,z,d.ds,d.ds++d.us++d.zs,nextMatrix p d x,r.ray.vert x,r.ray.cut x⟩
      [none,some (d.velocity v)]
  change : ∀ gs, Rediscovery p.g d.buds p.pts x (nextMatrix p d x) gs →
    Closed (advance p.g x) (runAll (nextMatrix p d x) gs) → limit d.caps (x+x)
  cost : Measured p d x

theorem actual (s : Scalars Q) (even : u.m % 2 = 0)
    (v : Valid u p) (base : Basis (matrix u) u.rows p.B)
    (pos : 0 < defect p.B (lines u)) (one : meet p = none) (two : discover p = none)
    (r : Setup u p d) : ∃ x, delta p d s = some x ∧ Fired r x := by
  have closed := ParityExplore.closed v one two
  have nd : (p.B++p.N++ends (d.ds.map d.t)).Nodup := by
    have m := (grouping _ _ _ _).nodup_iff.mp v.nd
    rw [r.rows,r.cols] at m
    exact ((split_dummy _).append_left _).nodup_iff.mp m
  have initial := v.initial
  rw [r.cuts] at initial
  have df : ∀ i j, p.M i j ≠ 0 →
      sep p.dual.S p.dual.q (d.ds++d.us++d.zs) i j ≤ p.dual.h i + p.dual.h j := by
    intro i j nz
    rw [←r.cuts]
    obtain ⟨x,y⟩ := v.support _ _ nz
    exact p.dual.feasible _ _ (.inl ⟨x,y,nz⟩)
  have rep := v.rep
  rw [r.rows,r.cols] at rep
  have fg := ParityClip.feasible r.geom initial df
  obtain ⟨x,hx,fire,repr,edits,change⟩ := ParityClip.next_step
    (ParityForest.paths (forest p.units)) v.part nd base pos (ParityPad.disjoint u)
    (padded u even) rep closed r.buds initial df r.ray r.geom s.unitW
    (by have := s.positive; grind) (fun a => ⟨s.half a,s.halves _⟩)
  have whole := (first_update fg (byList p.g d.buds p.pts) p.pts (limit d.caps)
    (show x+x ≤ x+x by grind)).mp fire
  have e : limit d.caps = (· ∈ d.caps.map (fun a => a+a)) := by
    funext y
    simp only [limit,List.mem_map]
    grind
  rw [e] at whole
  have support : ParityFinite.Support (axis p) p.M := by
    intro i j nz
    obtain ⟨a,b⟩ := v.support _ _ nz
    exact ⟨List.mem_append_left _ a,List.mem_append_right _ b⟩
  obtain ⟨best,doubles,total,len,short⟩ := ParityFinite.charged support d.buds p.pts
    (d.caps.map (fun c => c+c)) d.fee r.orderedRows fg
  have eq : (logs p d).1 = some (x+x) := by
    apply best_unique best
    exact ⟨fun z hz => (Option.some.inj hz) ▸ whole.1,fun z hz => ⟨_,rfl,whole.2 _ hz⟩⟩
  refine ⟨x,?_,hx,fire,?_,edits,change,eq,doubles,total,len,short⟩
  · rw [delta,eq,Option.map_some]
    have := s.halves (x+x)
    congr 1
    grind
  · rw [r.rows,r.cols]; exact repr

theorem decreases {r : Setup u p d} {x : Q} {a b : ParityTermination.Snapshot Nat Nat}
    (fire : Fired r x)
    (ed : ParityTermination.Step (lines u) p.B p.dual.S d.t p.M p.g d.buds p.pts d.caps x a b) :
    b.fuel < a.fuel := ParityTermination.decrease ed fire.change

#print axioms actual
#print axioms decreases
end ParityDial
