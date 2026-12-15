import PortChartTracks
import ForestBundle
import ForestGuided

namespace PortChart.Street.Spool
open Lean.Grind ForestChain PortChartRebase ParityRoute ParityCode ParityPrice
  ForestLine.Executable ParityUnits ParitySenderTrack ParityGrowthFork
open ParityPriceRead (Enc)
variable {P : Type} [IntModule P] [LE P] {s : Book P} {sc : Scalars P}
  {u : Units s.g Nat} {c : Cutout} {x y i j k l m n r : Nat} {xs ys : List Nat}
  {h : s.Catalogue sc}

noncomputable def word (h : s.Catalogue sc) (x : Nat) : Nat→Int :=
  if hx : s.g.role x=.plus then h.part ⟨x,hx⟩ else fun _=>0

noncomputable def stream (h : s.Catalogue sc) : List Nat → Nat → Int
  | [],_ => 0
  | i::is,l => word h i l + stream h is l

def before (s : Book P) (k : Nat) (f : Nat→Int) (l : Nat) : Int :=
  if s.depth (s.owner l)<s.depth k then f l else 0

theorem salute (h : s.Catalogue sc) (on : s.g.role x=.plus) (par : s.prev (s.g.block x)=some r) :
    Good s.ls s.sign (s.Own (s.g.block x)) (word h x) ∧
    Enc sc (s.g.h x-s.g.h r) (code (word h x) s.ls) := by
  obtain ⟨o,live,p,n,eq⟩ := h.sameSlot (show s.At _ x from ⟨on,rfl⟩)
  have mem := (live x).mpr ⟨on,rfl⟩
  rw [word,dite_eq_left on,eq ⟨x,on⟩ rfl]
  rw [par,Book.input] at p
  exact ⟨n (by simp [par]) x mem,p x mem⟩

theorem separate (h : s.Catalogue sc) (a : s.g.role x=.plus) (b : s.g.role y=.plus)
    (eq : s.g.block x=s.g.block y) (ne : x≠y) :
    ∃l,word h x l ≠ word h y l := by
  obtain ⟨o,live,_,_,out⟩ := h.sameSlot (show s.At _ x from ⟨a,rfl⟩)
  apply Classical.byContradiction
  intro none
  apply ne
  apply o.sep x y ((live _).mpr ⟨a,rfl⟩) ((live _).mpr ⟨b,eq.symm⟩)
  intro l
  have same : word h x l=word h y l := Classical.byContradiction (fun p=>none ⟨l,p⟩)
  rwa [word,word,dite_eq_left a,dite_eq_left b,out ⟨x,a⟩ rfl,out ⟨y,b⟩ eq.symm] at same

theorem blank (h : s.Catalogue sc) (ne : s.owner l≠s.g.block x) : word h x l=0 := by
  unfold word
  split
  next on => exact Classical.byContradiction (fun nz=>ne (((h.foot ⟨x,on⟩).1.used l nz).1))
  rfl

theorem muted (h : s.Catalogue sc) (absent : s.owner l∉xs.map s.g.block) :
    stream h xs l = 0 := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.mem_cons,_root_.not_or] at absent
    rw [stream,blank h absent.1,ih absent.2,Int.add_zero]

omit [LE P] [IntModule P] in
theorem separated (way : Way u i xs x) (a : k∈xs.map s.g.block) (b : j∈xs.map s.g.block)
    (eq : u.depth k=u.depth j) : k=j := by
  induction way with
  | last => contradiction
  | @next i d ds z _ _ tail ih =>
    rw [List.map_cons,List.mem_cons] at a b
    rcases a with rfl|a <;> rcases b with rfl|b
    · rfl
    · have := higherThan tail b
      omega
    · have := higherThan tail a
      omega
    exact ih a b

theorem exactWord (h : s.Catalogue sc) (way : Way u i xs x) (m : j∈xs)
    (eq : s.owner l = s.g.block j) : stream h xs l = word h j l := by
  induction way with
  | last => contradiction
  | @next i d ds z _ _ tail ih =>
    rw [stream]
    rcases List.mem_cons.mp m with rfl|m
    · rw [muted h (by rw [eq];exact fun h=>Nat.lt_irrefl _ (higherThan tail h)),Int.add_zero]
    have high := higherThan tail (List.mem_map.mpr ⟨j,m,rfl⟩)
    rw [blank h (by rw [eq];exact fun e=>Nat.lt_irrefl _ (e ▸ high)),Int.zero_add,ih m]

theorem witness (h : s.Catalogue sc) (prev : u.prev=s.prev) (way : Way u i xs x)
    (m : k∈xs.map s.g.block) :
    ∃j,j∈xs ∧ s.g.block j=k ∧ Good s.ls s.sign (s.Own k) (word h j) ∧
      ∀l,s.owner l=k → stream h xs l=word h j l := by
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
  obtain ⟨r,pr,_⟩ := prior way m
  rw [prev] at pr
  exact ⟨j,mj,rfl,(salute h (pointOn way mj) pr).1,fun _=>exactWord h way mj⟩

theorem streamLaw (h : s.Catalogue sc) (prev : u.prev=s.prev) (way : Way u i xs x)
    (nz : stream h xs l≠0) :
    s.owner l∈xs.map s.g.block ∧ l∈s.ls ∧ stream h xs l=s.sign l := by
  have m : s.owner l∈xs.map s.g.block := Classical.byContradiction (fun n=>nz (muted h n))
  obtain ⟨j,_,_,good,hit⟩ := witness h prev way m
  rw [hit l rfl] at nz ⊢
  exact ⟨m,(good.used _ nz).2⟩

theorem streamed (h : s.Catalogue sc) (prev : u.prev=s.prev) (way : Way u i xs x) :
    Enc sc (s.g.h x-s.g.h i) (code (stream h xs) s.ls) := by
  induction way with
  | @last i _ =>
    rw [show s.g.h i-s.g.h i=0 by grind only]
    have z : ∀ ls,code (stream h []) ls=0 := by
      intro ls
      induction ls with
      | nil => rfl
      | cons l ls ih => rw [ParityRoute.code,ih,stream];omega
    rw [z]
    change (0:P)+0=(0:Int) • sc.unitW
    grind only
  | @next i j js x sj pr tail ih =>
    rw [prev] at pr
    have p := (salute h sj pr).2
    rw [ParityChain.code_add _ (stream h (j::js)) (word h j) (stream h js) (fun _ _=>rfl),
      show s.g.h x-s.g.h i=(s.g.h j-s.g.h i)+(s.g.h x-s.g.h j) by grind only]
    exact ParityPriceRead.add sc p ih

theorem behind (h : s.Catalogue sc) (dep : u.depth=s.depth) (way : Way u i xs x)
    (le : s.depth (s.owner l)≤s.depth (s.g.block i)) : stream h xs l=0 := by
  apply muted
  intro m
  have q := higherThan way m
  rw [dep] at q
  omega

theorem prepend (h : s.Catalogue sc) (dep : u.depth=s.depth) (way : Way u j xs x)
    (m : k∈xs.map s.g.block) (l : Nat) :
    before s k (stream h (j::xs)) l = word h j l + before s k (stream h xs) l := by
  unfold before
  split
  · rfl
  next no =>
    rw [blank h (by
      intro eq
      have q := higherThan way m
      rw [dep] at q
      exact no (eq.symm ▸ q)),Int.add_zero]

theorem prefixCost (h : s.Catalogue sc) (prev : u.prev=s.prev) (dep : u.depth=s.depth)
    (way : Way u i xs x) (m : k∈xs.map s.g.block) :
    Enc sc (-s.g.h (s.gate k)-s.g.h i) (code (before s k (stream h xs)) s.ls) := by
  induction way with
  | last => contradiction
  | @next i j js x sj pr tail ih =>
    rw [prev] at pr
    rcases List.mem_cons.mp m with rfl|m
    · have none : before s (s.g.block j) (stream h (j::js)) = stream h [] := by
        funext l
        unfold before
        rw [stream,stream]
        split
        next lt =>
          rw [blank h (by intro eq;rw [eq] at lt;omega),behind h dep tail (Nat.le_of_lt lt),Int.add_zero]
        rfl
      have p := (h.parent _ _ sj pr).2.2.2
      rw [none,show -s.g.h (s.gate (s.g.block j))=s.g.h i by grind only]
      exact streamed h prev (.last (h.parent _ _ sj pr).1)
    rw [ParityChain.code_add _ (before s k (stream h (j::js))) (word h j)
      (before s k (stream h js)) (fun l _=>prepend h dep tail m l)]
    rw [show -s.g.h (s.gate k)-s.g.h i=(s.g.h j-s.g.h i)+(-s.g.h (s.gate k)-s.g.h j)
      by grind only]
    exact ParityPriceRead.add sc (salute h sj pr).2 (ih m)

theorem prefixStart (h : s.Catalogue sc) (dep : u.depth=s.depth)
    (way : Way u i xs x) (m : k∈xs.map s.g.block) (e : u.prev k=some i) (l : Nat) :
    before s k (stream h xs) l=0 := by
  cases way with
  | last => contradiction
  | @next i j js x sj pr tail =>
    rcases List.mem_cons.mp m with rfl|m
    · unfold before
      split
      next lt =>
        rw [stream,blank h (by intro eq;rw [eq] at lt;omega),
          behind h dep tail (Nat.le_of_lt lt),Int.add_zero]
      rfl
    obtain ⟨r,f,p⟩ := prior tail m
    rw [e] at f
    have z := Option.some.inj f
    have first := (u.parent j i sj pr).2
    subst r
    rcases p.2 with ⟨eq,_⟩|m'
    · rw [eq] at first;omega
    have := higherThan tail m'
    omega

#print axioms salute
#print axioms separate
#print axioms blank
#print axioms muted
#print axioms separated
#print axioms exactWord
#print axioms witness
#print axioms streamLaw
#print axioms streamed
#print axioms behind
#print axioms prepend
#print axioms prefixCost
#print axioms prefixStart
end PortChart.Street.Spool
