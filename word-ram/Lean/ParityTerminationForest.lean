import ParityTermination
import ParityForecast

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
An absolute bound on initial credits. Count the full family, including
the roots already absorbed by fresh contractions that have no tokens.
Only one wrap per leaf, and at most one parent per child, are used.
-/
namespace ParityTerminationForest
open ParityLayout ParityBridge ParityBud ParityTermination
variable {V J : Type}

structure Fork (J : Type) where
  parent : J
  first : J
  second : J
  rest : List J

def children (b : Fork J) := b.first::b.second::b.rest

structure Family (V J : Type) where
  singles : List (J × (V × V))
  wraps : List (J × J)
  forks : List (Fork J)

def nodes (f : Family V J) :=
  f.singles.map Prod.fst ++ f.wraps.map Prod.fst ++ f.forks.map Fork.parent

def below (f : Family V J) :=
  f.wraps.map Prod.snd ++ f.forks.flatMap children

def names (s : Snapshot V J) := (s.active ++ s.hidden).map key

def Shape (s : Snapshot V J) (G : Pairs V) : Prop :=
  ∃ f : Family V J,
    (f.singles.map Prod.snd).Perm G ∧
    (names s).Nodup ∧ names s ⊆ nodes f ∧
    (below f).Nodup ∧ below f ⊆ nodes f ∧
    f.wraps.map Prod.snd ⊆ f.singles.map Prod.fst

theorem branches (bs : List (Fork J)) : 2 * bs.length ≤ (bs.flatMap children).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    have h : 2 ≤ (children b).length := by simp [children]
    omega

variable {s s' : Snapshot V J} {G : Pairs V}

theorem population (h : Shape s G) : s.active.length + s.hidden.length ≤ 3 * G.length := by
  classical
  obtain ⟨f,l,nd,sub,unique,exist,unary⟩ := h
  have used := ParityForecast.distinct_cost nd (fun _ hi => sub hi)
  have edges := ParityForecast.distinct_cost unique (fun _ hi => exist hi)
  have wrapped := ParityForecast.distinct_cost (List.nodup_append.mp unique).1
    (fun _ hi => unary hi)
  have arity := branches f.forks
  have count := l.length_eq
  simp only [names,nodes,below,List.length_map,List.length_append] at used edges wrapped count
  omega

theorem linear (h : Shape s G) : s.fuel ≤ 9 * G.length := by
  have := population h
  have := bound s
  omega

theorem width (js : List Nat) : js.length ≤ tokens js ∧ js.sum ≤ 2 * tokens js := by
  induction js with
  | nil => simp [tokens]
  | cons i js ih =>
    simp only [tokens,List.length_cons,List.sum_cons,List.map_cons] at *
    omega

/-- A log of structural edits, with the arity of each contraction and
the names of all removed old units. -/
theorem charged {w : V → ParityGuard.Role → Prop} {gone : List J} {joins : List Nat}
    (h : Shape s G) (force : ∀ x r, w x r → r = .plus) (e : Edit w s s' gone joins) :
    s'.fuel + gone.length + joins.length ≤ 9 * G.length ∧
    2*s'.fuel + 2*gone.length + joins.sum ≤ 18 * G.length := by
  have cost := (account force e).1
  have := width joins
  have := linear h
  omega

#print axioms branches
#print axioms population
#print axioms linear
#print axioms width
#print axioms charged
end ParityTerminationForest
