import FiveRoundsLedger
import FiveScanOuter
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Finite-prefix resource ledger for the single-port algorithm.
A single local parent can contain arbitrarily many rounds. The unit-name
and parent-name pools, not a budget restarted at each parent, pay for them.
The `Chain` hypotheses are the combinatorial consequences of the two
no-stagnation arguments; the adjacency and cardinality bounds are outputs.
-/
namespace PortLedger
open FiveRoundsLedger (Family nodes below branches Fork)
open FiveScanCost (capacity)
open FiveScanOuter (Chain)

def cuts (f : Family) := f.wraps.map Prod.fst ++ f.forks.map Fork.root

structure Forest (g : Nat) (f : Family) : Prop where
  leaves : f.singles.length ≤ g
  once : (below f).Nodup
  owned : below f ⊆ nodes f
  direct : f.wraps.map Prod.snd ⊆ f.singles

theorem forest_bound {g : Nat} {f : Family} (h : Forest g f) :
    (cuts f).length ≤ 2*g := by
  have leaf := h.leaves
  have total := capacity h.once h.owned
  have wrapped := capacity (List.nodup_append.mp h.once).1 h.direct
  have branch := branches f.forks
  simp only [cuts,below,nodes,List.length_map,List.length_append] at *
  omega

/- Charge adjacent gaps to either endpoint's creation, or to an
intervening event. Retain one extra copy of the left endpoint's supply
in the induction invariant. -/
section Gaps
variable {α : Type} (hit spend : α → List Nat)

def Gap (x y : α) := hit x ≠ [] ∨ hit y ≠ [] ∨ spend x ≠ []

def first : List α → Nat
  | [] => 0
  | x::_ => (hit x).length

theorem gaps {xs : List α} (h : Chain (Gap hit spend) xs) :
    xs.length + first hit xs ≤ 1 + 2*(xs.flatMap hit).length + (xs.flatMap spend).length := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    cases xs with
    | nil => simp only [first,List.length_cons,List.length_nil,List.flatMap_cons,
        List.length_append,List.flatMap_nil]; omega
    | cons y ys =>
      obtain ⟨gap,tail⟩ := h
      have prev := ih tail
      have one : 0 < (hit x).length + (hit y).length + (spend x).length := by
        rcases gap with a | a | a <;> have := List.length_pos_iff.mpr a <;> omega
      rw [first] at prev
      rw [List.length_cons,first,List.flatMap_cons (f:=hit),List.flatMap_cons (f:=spend),List.length_append,
        List.length_append] -- both hit and spend
      omega
end Gaps

inductive Event where
  | idle
  | wrap (root child : Nat)
  | join (root left right : Nat) (others : List Nat)

def born : Event → List Nat
  | .idle => []
  | .wrap v _ | .join v _ _ _ => [v]

def children : Event → List Nat
  | .idle => []
  | .wrap _ c => [c]
  | .join _ l r s => l::r::s

def line : Event → List Nat
  | .wrap _ c => [c]
  | _ => []

def fork : Event → List Nat
  | .join v _ _ _ => [v]
  | _ => []

theorem arity (es : List Event) :
    (es.flatMap born).length = (es.flatMap line).length + (es.flatMap fork).length ∧
    (es.flatMap born).length + (es.flatMap fork).length ≤ (es.flatMap children).length ∧
    (es.flatMap line).Sublist (es.flatMap children) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    refine ⟨?_,?_,?_⟩
    · cases e <;> simp only [List.flatMap_cons,born,line,fork,List.length_append,
        List.length_cons,List.length_nil] <;> omega
    · cases e <;> simp only [List.flatMap_cons,born,fork,children,List.length_append,
        List.length_cons,List.length_nil] <;> omega
    · rw [List.flatMap_cons,List.flatMap_cons]
      exact List.Sublist.append (by cases e <;> simp [line,children]) ih.2.2

structure Outside where
  event : Event
  drops : List Nat
  discovered : List Nat
  promoted : List Nat

def Outside.create (s : Outside) := born s.event
def Outside.sons (s : Outside) := children s.event
def Outside.after (s : Outside) := s.drops ++ s.discovered ++ s.promoted

theorem intervening (xs : List Outside) :
    (xs.flatMap Outside.after).length =
      (xs.flatMap Outside.drops).length + (xs.flatMap Outside.discovered).length +
      (xs.flatMap Outside.promoted).length := by
  induction xs with
  | nil => simp
  | cons s ss ih =>
    simp only [List.flatMap_cons,Outside.after,List.length_append]
    omega

structure Local where
  parent : Nat
  rounds : List Event

/-- Only after the first local search is the no-stagnation test needed.
At these later rounds any creation has at least two children. -/
def Progress (s : Local) :=
  Chain (Gap fork (fun _ => [])) s.rounds.tail

theorem local_count (s : Local) (h : Progress s) :
    s.rounds.length ≤ 2 + 2*(s.rounds.flatMap fork).length := by
  have aux := gaps _ _ h
  have empty (xs : List Event) : xs.flatMap (fun _ => ([] : List Nat)) = [] := by
    induction xs <;> simp_all only [List.flatMap_nil,List.flatMap_cons,List.nil_append]
  rw [empty,List.length_nil] at aux
  cases he : s.rounds with
  | nil => simp
  | cons e es =>
    rw [he,List.tail_cons] at aux
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

def history (ps : List Local) := ps.flatMap Local.rounds

theorem all_parents (ps : List Local) (h : ∀ s ∈ ps, Progress s) :
    (history ps).length ≤ 2*ps.length + 2*((history ps).flatMap fork).length := by
  induction ps with
  | nil => simp [history]
  | cons s ss ih =>
    have old := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have new := local_count s (h _ List.mem_cons_self)
    rw [show history (s::ss) = s.rounds ++ history ss by rfl,List.length_append,
      List.length_cons,List.flatMap_append,List.length_append]
    omega

structure Record where
  start : Family
  last : Family
  out : List Outside
  inside : List Local
  original : List Nat
  supply : List Nat

def Record.pool (d : Record) := d.original ++ cuts d.start ++ d.out.flatMap Outside.create
def Record.localEvents (d : Record) := history d.inside

def UniqueIn (xs ys : List Nat) := xs.Nodup ∧ xs ⊆ ys

theorem placed {xs ys : List Nat} (h : UniqueIn xs ys) : xs.length ≤ ys.length :=
  capacity h.1 h.2

/-- The two discovery lists refer to distinct status transitions:
unseen to reached, and negative to positive. A birth survives externally;
an expansion retires an old cut. The supply list contains one name per
first appearance over all local parents. No count of searches, rank
insertions, or physical memory operations occurs here. -/
structure Valid (g : Nat) (d : Record) : Prop where
  initial : Forest g d.start
  final : Forest g d.last
  lines : d.original.length ≤ g
  survives : UniqueIn (d.out.flatMap Outside.create) (cuts d.last)
  old : UniqueIn (d.out.flatMap Outside.drops) (cuts d.start)
  once : UniqueIn (d.out.flatMap Outside.sons) d.pool
  discovered : UniqueIn (d.out.flatMap Outside.discovered) d.pool
  promoted : UniqueIn (d.out.flatMap Outside.promoted) d.pool
  linked : Chain (Gap Outside.create Outside.after) d.out
  parents : UniqueIn (d.inside.map Local.parent) (cuts d.last)
  localProgress : ∀ s ∈ d.inside, Progress s
  firstUnits : d.supply.length ≤ g
  consumed : UniqueIn (d.localEvents.flatMap children)
    (d.supply ++ d.localEvents.flatMap born)
  unary : d.localEvents.flatMap line ⊆ d.supply

/-- One possible final augmentation search is charged even for a prefix
not yet reaching it. -/
def calls (d : Record) := d.out.length + 1 + d.localEvents.length
def created (d : Record) := (d.out.flatMap Outside.create).length +
    (d.localEvents.flatMap born).length
def expanded (d : Record) := (d.out.flatMap Outside.drops).length + d.inside.length
def absorbed (d : Record) := (d.out.flatMap Outside.sons).length +
    (d.localEvents.flatMap children).length
def names (g : Nat) (d : Record) :=
    2*g + 2*(cuts d.start).length + 2*created d + 2*d.inside.length

structure Totals (g : Nat) (d : Record) : Prop where
  external : d.out.length + 1 ≤ 18*g
  internal : d.localEvents.length ≤ 2*d.inside.length + 2*d.supply.length
  outerKids : (d.out.flatMap Outside.sons).length ≤ 5*g
  innerKids : (d.localEvents.flatMap children).length ≤ 3*d.supply.length
  copied : d.inside.length ≤ 2*g
  cutsAtExchange : (cuts d.last).length ≤ 2*g
  searches : calls d ≤ 24*g
  liveNames : names g d ≤ 18*g
  births : created d ≤ 4*g
  deaths : expanded d ≤ 4*g
  joins : absorbed d ≤ 8*g

theorem totals {g : Nat} {d : Record} (hg : 0 < g) (h : Valid g d) : Totals g d := by
  have initial := forest_bound h.initial
  have final := forest_bound h.final
  have lines := h.lines
  have survive := placed h.survives
  have retire := placed h.old
  have edge := placed h.once
  have reach := placed h.discovered
  have promote := placed h.promoted
  have space : d.pool.length ≤ 5*g := by
    rw [Record.pool,List.length_append,List.length_append]
    omega
  have ex := gaps _ _ h.linked
  rw [intervening] at ex
  have start := h.firstUnits
  have all := placed h.parents
  rw [List.length_map] at all
  have use := placed h.consumed
  rw [List.length_append] at use
  obtain ⟨eq,loss,sub⟩ := arity d.localEvents
  have wraps := capacity (List.Nodup.sublist sub h.consumed.1) h.unary
  have locals : d.localEvents.length ≤ 2*d.inside.length + 2*(d.localEvents.flatMap fork).length :=
    all_parents d.inside h.localProgress
  constructor <;> (try simp only [calls,names,created,expanded,absorbed]) <;> omega

#print axioms totals
end PortLedger
