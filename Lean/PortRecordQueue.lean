import PortRecordInstall

/-! A class is supplied as a compact increasing subarray of axis
labels. We merge that array with the consecutive key stream. A dark
leaf is skipped without reading a ghost endpoint or constructing a
heap path, and the input array is never modified. -/
namespace PortRecordArena
open Lean.Grind ParityCode ParityMachine PortChart PortDeadlineModel
open PeelArray (Block)

def select := fork (.le 93 92) skip
  (block [.get 91 92] ;;ₚ fork (.le 91 90) insert skip)
def bump : List Atom := [.inc 88,.inc 88,.inc 88,.inc 90]
def step := select ;;ₚ block bump
def stream := loop (.le 89 88) step

namespace Zone
variable {F P : Type} {g : Zone} {x y z : Ctrl F P} {i n : Nat} {xs ys : List Nat}

def chosen (x : Ctrl F P) := x.index 92<x.index 93 ∧ x.index (x.index 92)≤x.index 90

structure Waiting (g : Zone) (x : Ctrl F P) (xs : List Nat) (i : Nat) (ys : List Nat) :
    Prop where
  low : 100≤x.index 92
  high : x.index 93≤g.R
  endPtr : x.index 92+ys.length=x.index 93
  block : Block x.index (x.index 92) ys
  ordered : ys.Pairwise (· < ·)
  link : ∀ j, j∈ys ↔ i≤j ∧ j∈xs

def Queue (g : Zone) (x : Ctrl F P) (xs : List Nat) (i : Nat) :=
  ∃ ys, g.Waiting x xs i ys

theorem Queue.chosenIff (q : g.Queue x xs i) (atI : x.index 90=i) :
    chosen x ↔ i∈xs := by
  obtain ⟨ys,w⟩ := q
  have endP := w.endPtr
  cases ys with
  | nil =>
    simp only [List.length_nil] at endP
    have no : i∉xs := fun h => by
      have t := (w.link i).mpr ⟨Nat.le_refl _,h⟩
      contradiction
    exact iff_of_false (fun h => by unfold chosen at h;omega) no
  | cons a as =>
    rw [List.length_cons] at endP
    have low := (w.link a).mp List.mem_cons_self
    have head : x.index (x.index 92)=a := w.block.1
    rw [chosen,atI,head]
    have order := (List.pairwise_cons.mp w.ordered).1
    constructor
    · intro e
      have := low.2
      rwa [show i=a by omega]
    intro h
    have seen := (w.link i).mpr ⟨Nat.le_refl _,h⟩
    rcases List.mem_cons.mp seen with eq|m
    · exact ⟨by omega,by omega⟩
    have := order i m
    omega

theorem Queue.moved (q : g.Queue x xs i)
    (r : g.Guard x y) (read : y.index 92=x.index 92+(if i∈xs then 1 else 0))
    (stop : y.index 93=x.index 93) : g.Queue y xs (i+1) := by
  obtain ⟨ys,w⟩ := q
  have len := w.endPtr
  have lo := w.low
  have hi := w.high
  have b : Block y.index (x.index 92) ys :=
    w.block.copy (fun _ _ _ => r.keep _ (by omega) (by omega))
  by_cases hit : i∈xs
  · rw [ite_eq_left hit] at read
    have named := (w.link i).mpr ⟨Nat.le_refl _,hit⟩
    cases ys with
    | nil => contradiction
    | cons a as =>
      rw [List.length_cons] at len
      have low := (w.link a).mp List.mem_cons_self
      obtain ⟨before,after⟩ := List.pairwise_cons.mp w.ordered
      have first : i=a := by
        rcases List.mem_cons.mp named with e|m
        · exact e
        have := before i m
        omega
      subst a
      refine ⟨as,by omega,by omega,by omega,by rw [read];exact b.2,after,?_⟩
      intro j
      constructor
      · exact fun m => ⟨before j m,((w.link j).mp (List.mem_cons_of_mem _ m)).2⟩
      intro h
      exact (List.mem_cons.mp ((w.link j).mpr ⟨by omega,h.2⟩)).resolve_left (by omega)
  rw [ite_eq_right hit,Nat.add_zero] at read
  refine ⟨ys,by omega,by omega,by omega,by rw [read];exact b,w.ordered,?_⟩
  intro j
  rw [w.link]
  constructor
  · rintro ⟨a,m⟩
    have ne : j≠i := fun e => hit (e ▸ m)
    exact ⟨by omega,m⟩
  exact fun h => ⟨by omega,h.2⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P}

theorem visit (r : g.Resident x) (hi : i<g.size) (q : x.index 88=g.id i)
    (a : g.Queue x xs i) (loc : x.index 90=i) :
    ∃ z, Runs sc u select x z (28*g.depth+14) ∧ g.Visit x z (if i∈xs then 1 else 0) ∧
      g.heap.state z = if i∈xs then
        ((g.heap.state x).set (PortRecordRoute.traceAt g.depth i) (cand x (g.id i))).1
        else g.heap.state x := by
  have yes := a.chosenIff loc
  by_cases e : x.index 93 ≤ x.index 92
  · have ne : i∉xs := fun h => (Nat.not_lt.mpr e) (yes.mpr h).1
    rw [ite_eq_right ne,ite_eq_right ne]
    refine ⟨x,?_,.refl _ _,rfl⟩
    exact (Runs.yes (d:=.le 93 92) e (Runs.skip sc u x) _).mono (by omega)
  let y := after sc x [.get 91 92]
  obtain ⟨f,k⟩ := scratch r 91 (by decide) (by decide) (by decide) (x.index (x.index 92))
  have v : g.Visit x y 0 := ⟨f,rfl,rfl,rfl,rfl,rfl⟩
  have k' : g.heap.state y=g.heap.state x := k
  have cmp : test y (.le 91 90) ↔ i∈xs :=
    ⟨fun m => yes.mp ⟨by omega,m⟩,fun m => (yes.mpr m).2⟩
  have testNo : ¬test x (.le 93 92) := e
  have ahead := straight sc u x [.get 91 92]
  by_cases hit : i∈xs
  · obtain ⟨z,run,m,s⟩ := install (sc:=sc) (u:=u) (f.resident r) hi q
    rw [ite_eq_left hit,ite_eq_left hit]
    refine ⟨z,?_,v.thenDo m,?_⟩
    · exact (Runs.no testNo (ahead.seq (Runs.yes (cmp.mpr hit) run skip)) skip).mono
        (by change 1+(28*g.depth+10+1)+2 ≤ _;omega)
    change g.heap.state z = _
    have eq : cand y (g.id i)=cand x (g.id i) := rfl
    change g.heap.state z=((g.heap.state y).set _ (cand y (g.id i))).1 at s
    rw [s,k',eq]
  rw [ite_eq_right hit,ite_eq_right hit]
  refine ⟨y,?_,v,k'⟩
  exact (Runs.no testNo (ahead.seq (Runs.no (mt cmp.mp hit) (Runs.skip sc u y) insert)) skip).mono
    (by change 1+(0+2)+2 ≤ _;omega)
#print axioms Queue.chosenIff
#print axioms Queue.moved
#print axioms visit

end Zone
end PortRecordArena
