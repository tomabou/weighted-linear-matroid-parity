import ParitySenderClose

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An executable static scan at a search boundary. One candidate per
current sender, one oriented field read per candidate. This is a
specification with a linear list lookup, not a time bound on indexing.
-/
namespace ParitySenderScan
open Lean.Grind ParityUnits ParityGuard ParityBR ParitySenderTrack ParitySenderPair
  ParitySenderReal ParitySenderCuts ParitySenderClose ParityBud ParityLayout
variable {V K L P : Type} {g : Frame V K P} {u : Units g L} {G : Graph V}
  {x y i j : V} (A : Atlas u G) {pts : List V}
def key (u : Units g L) (i : V) : Int := u.value (g.h i)

def wanted (u : Units g L) (k : Int) (j : V) :=
  decide (g.role j = .plus ∧ key u j = k)

variable [DecidableEq K]

def slot (pts : List V) (i : V) : Option (V × V) := do
  if g.role i ≠ .plus then return ← none
  let j ← pts.find? (wanted u (A.shift - key u i))
  if g.block i = g.block j then return ← none
  return (i,j)

def queries (pts : List V) := pts.filterMap (slot A pts)

theorem linear (p : List V) : (queries A p).length ≤ p.length :=
  List.length_filterMap_le _ _

theorem sound (h : (x,y) ∈ queries A pts) : Strong g x y := by
  obtain ⟨i,_,e⟩ := List.mem_filterMap.mp h
  by_cases si : g.role i = .plus
  · cases m : pts.find? (wanted u (A.shift - key u i)) with
    | none => simp [slot,si,m] at e
    | some j =>
      have test0 := List.find?_some m
      have sj : g.role j = .plus := (_root_.of_decide_eq_true test0).1
      by_cases ne : g.block i = g.block j
      · simp [slot,si,m,ne] at e
      · simp [slot,si,m,ne] at e
        obtain ⟨rfl,rfl⟩ := e
        exact ⟨ne,si,sj⟩
  · simp [slot,si] at e

theorem complete (live : ∀ x, g.role x = .plus → x ∈ pts)
    (s : Strong g x y) (e : G.edge x y) : (x,y) ∈ queries A pts := by
  obtain ⟨ne,sx,sy⟩ := s
  have eq : key u x + key u y = A.shift := A.tight x y ⟨ne,sx,sy⟩ e
  have got : pts.find? (wanted u (A.shift - key u x)) = some y := by
    apply find_unique (live y sy)
    · exact decide_eq_true ⟨sy,by omega⟩
    · intro z _ hit
      obtain ⟨sz,code⟩ := _root_.of_decide_eq_true hit
      exact ParitySender.same (forest u) sz sy (show key u z = key u y by omega)
  refine List.mem_filterMap.mpr ⟨x,live x sx,?_⟩
  unfold Outside at ne
  simp [slot,sx,got,ne]

variable {F C Q : Type} [Field F] [DecidableEq V] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {M : V → V → F} {X Y : List V}
  (d : ParityTight.Dual G (ParityNonzero.edge M X Y) C Q)

def readOne (M : V → V → F) (X Y : List V) (i j : V) :=
  if i ∈ X ∧ j ∈ Y then decide (M i j ≠ 0)
  else if j ∈ X ∧ i ∈ Y then decide (M j i ≠ 0)
  else false

def check (p : V × V) :=
  decide (sep d.S d.q d.cs p.1 p.2 = d.h p.1 + d.h p.2) && readOne M X Y p.1 p.2

def find (pts : List V) := (queries A pts).find? (check d)

omit [DecidableEq K] in
theorem test (nd : ∀ i ∈ X, i ∉ Y) :
    check d (i,j) = true ↔ G.edge i j := by
  rw [d.edge]
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,readOne,ParityNonzero.edge]
  by_cases f : i ∈ X ∧ j ∈ Y
  · rw [if_pos f,decide_eq_true_eq]
    have n := nd i f.1
    grind
  · rw [if_neg f]
    split <;> grind

theorem missed (nd : ∀ i ∈ X, i ∉ Y) (live : ∀ x, g.role x = .plus → x ∈ pts) :
    find A d pts = none ↔ ∀ i j, Strong g i j → ¬ G.edge i j := by
  rw [find,List.find?_eq_none]
  constructor
  · intro no i j s e
    exact no _ (complete A live s e) ((test d nd).mpr e)
  · rintro no ⟨i,j⟩ h yes
    exact no i j (sound A h) ((test d nd).mp yes)

theorem found (nd : ∀ i ∈ X, i ∉ Y) (h : find A d pts = some (x,y)) :
    Strong g x y ∧ G.edge x y ∧
      ∀ i j, Strong g i j → G.edge i j → (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  have s := sound A (List.mem_of_find?_eq_some h)
  have e := (test d nd).mp (List.find?_some h)
  exact ⟨s,e,fun i j t p => collision A t.2.1 t.2.2 s.2.1 s.2.2 t.1 s.1 p e⟩

theorem classify (nd : ∀ i ∈ X, i ∉ Y) (live : ∀ x, g.role x = .plus → x ∈ pts)
    (loc : Local A) (marks : Marks A) {B : List V} {input : Pairs V}
    (reals : Real A B input) :
    (queries A pts).length ≤ pts.length ∧
      match find A d pts with
      | none => ∀ i j, Strong g i j → ¬ G.edge i j
      | some (i,j) =>
        Strong g i j ∧ G.edge i j ∧ (root u i = root u j ∨
          (path A i j).Nodup ∧ Unique G (fun z => z ∈ path A i j) ∧
          ParityDefect.AP1 B (path A i j) input ∧
          ∀ s, G.pos (fun t => s t = true) → Odd s (path A i j)) := by
  refine ⟨linear A _,?_⟩
  cases f : find A d pts with
  | none => exact (missed A d nd live).mp f
  | some p =>
    obtain ⟨i,j⟩ := p
    obtain ⟨s,e,_⟩ := found A d nd f
    refine ⟨s,e,?_⟩
    by_cases eq : root u i = root u j
    · exact .inl eq
    · obtain ⟨n,m⟩ := ap3 s.2.1 s.2.2 eq e loc
      exact .inr ⟨n,m,ap1 s.2.1 s.2.2 eq reals,fun _ p => oddPath s.2.1 s.2.2 eq loc marks p⟩

theorem hit {B N B' N' D E U W H R Z : List V} {old new : List C}
    {p : C → ParityPeelPass.Gate V} {input : Pairs V}
    (d₀ : ParityTight.Dual G (ParityNonzero.edge M (B++(D++U)) (N++(E++W))) C Q)
    (z : Slots d₀ B' N' H R Z p old new)
    (answer : find A d₀ pts = some (x,y)) (diff : root u x ≠ root u y)
    (loc : Local A) (marks : Marks A) (real : Real A B input)
    (split : (path A x y).Perm ((R++U)++(Z++W))) : Hit A x y B input R U Z W := by
  have nd : ∀ i ∈ B++(D++U), i ∉ N++(E++W) :=
    fun i hi hn => (ParityConnectLabels.labels z.labels).sep i hn (List.mem_append.mpr (.inl hi))
  obtain ⟨s,e,_⟩ := found A d₀ nd answer
  exact ⟨s.2.1,s.2.2,diff,e,loc,marks,real,split⟩

#print axioms linear
#print axioms sound
#print axioms complete
#print axioms test
#print axioms missed
#print axioms found
#print axioms classify
#print axioms hit
end ParitySenderScan
