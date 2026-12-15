import ParityGuard

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
§§4.3, 5.3 and 6.2. Cost of actual equal-height bucket visits.
Full synchronous row/column grafts use one discovery list for both
their coordinate charge and the comparison of consecutive searches.
-/
namespace FiveRoundsWork
open Lean.Grind ParityGuard
variable {F Q : Type}

structure Pass (Q : Type) where
  g : Frame Nat Nat Q
  senders : List Nat
  axis : List Nat

structure Indexed (n : Nat) (p : Pass Q) : Prop where
  bounded : ∀ i ∈ p.axis, i < n
  once : p.axis.Nodup
  queue : p.senders.Nodup
  eligible : ∀ i ∈ p.senders, p.g.role i = .plus
  chart : Nonempty (Paths p.g Nat)

theorem small {n : Nat} {xs : List Nat} (nd : xs.Nodup)
    (m : ∀ i ∈ xs, i < n) : xs.length ≤ n := by
  simpa using ParityForecast.distinct_cost (ledger := List.range n) nd
    (fun i hi => List.mem_range.mpr (m i hi))

section Buckets
variable [IntModule Q] [DecidableEq Q]

def bucket (p : Pass Q) (s : Nat) := p.axis.filter (fun y => decide (p.g.h s = -p.g.h y))
def visits (p : Pass Q) := p.senders.flatMap (bucket p)

theorem disjoint {n : Nat} {p : Pass Q} (h : Indexed n p) :
    (visits p).Nodup := by
  obtain ⟨chart⟩ := h.chart
  have unique := unique_from_paths chart
  have aux (ss : List Nat) (nd : ss.Nodup) (sub : ss ⊆ p.senders) :
      (ss.flatMap (bucket p)).Nodup := by
    induction ss with
    | nil => exact .nil
    | cons s ss ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨h.once.filter _,
        ih tail (fun _ m => sub (List.mem_cons_of_mem _ m)),?_⟩
      rintro i hi j hj rfl
      obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp hj
      have ss' := h.eligible _ (sub List.mem_cons_self)
      have st := h.eligible _ (sub (List.mem_cons_of_mem _ ht))
      have eq : p.g.h s = p.g.h t :=
        (_root_.of_decide_eq_true (List.mem_filter.mp hi).2).trans
          (_root_.of_decide_eq_true (List.mem_filter.mp mem).2).symm
      exact fresh ((unique _ _ ss' st eq).symm ▸ ht)
  exact aux _ h.queue (fun _ m => m)

theorem pass {n : Nat} {p : Pass Q} (h : Indexed n p) : (visits p).length ≤ n := by
  apply small (disjoint h)
  intro i m
  obtain ⟨_,_,hi⟩ := List.mem_flatMap.mp m
  exact h.bounded i (List.mem_filter.mp hi).1

def lookups (ps : List (Pass Q)) := (ps.flatMap visits).length

theorem passes {n : Nat} {ps : List (Pass Q)} (h : ∀ p ∈ ps, Indexed n p) :
    lookups ps ≤ ps.length*n := by
  unfold lookups
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))
      (pass (h _ List.mem_cons_self))
end Buckets

structure Batch where
  row : Bool
  r : Nat
  d : Nat
  body : List Nat

def cells (jobs : List Batch) := jobs.flatMap fun b => b.d::b.body

/-- Use original unit names throughout the search. A graft acts on
one previously undiscovered unit. An already marked unit can never
be the next graft recipient. -/
inductive Visits (n : Nat) (owner : Nat → Nat) : List Nat → List Batch → Prop where
  | nil (seen) : Visits n owner seen []
  | next {seen b bs}
      (fresh : owner b.d ∉ seen)
      (bounded : ∀ j ∈ b.d::b.body, j < n)
      (locality : ∀ j ∈ b.body, owner j = owner b.d)
      (once : (b.d::b.body).Nodup)
      (tail : Visits n owner (owner b.d::seen) bs) : Visits n owner seen (b::bs)

variable {n : Nat} {owner : Nat → Nat} {seen : List Nat} {bs : List Batch}

theorem coordinate (h : Visits n owner seen bs) :
    (cells bs).Nodup ∧ ∀ i ∈ cells bs, i < n ∧ owner i ∉ seen := by
  induction h with
  | nil => simp [cells]
  | @next seen b bs fresh bounded locality once _ ih =>
    have same : ∀ i ∈ b.d::b.body, owner i = owner b.d :=
      fun i hi => (List.mem_cons.mp hi).elim (fun e => congrArg owner e) (locality i)
    change ((b.d::b.body) ++ cells bs).Nodup ∧ _
    constructor
    · refine List.nodup_append.mpr ⟨once,ih.1,?_⟩
      rintro i hi j hj rfl
      exact (ih.2 i hj).2 (List.mem_cons.mpr (.inl (same i hi)))
    · intro i hi
      rcases List.mem_append.mp hi with old|new
      · exact ⟨bounded i old,by rw [same _ old]; exact fresh⟩
      exact ⟨(ih.2 i new).1,fun m => (ih.2 i new).2 (List.mem_cons_of_mem _ m)⟩

theorem charge (h : Visits n owner seen bs) : (cells bs).length ≤ n :=
  small (coordinate h).1 (fun _ m => ((coordinate h).2 _ m).1)

abbrev Table (F : Type) := Nat → Nat → F
def get (A : Table F) (row : Bool) (s y : Nat) := if row then A y s else A s y

variable [Field F]

/-- Full Graft, in the unchanged index orientation. -/
def graft (A : Table F) (b : Batch) (i j : Nat) :=
  if b.row then
    if i ∈ b.body then A i j - (A i b.r / A b.d b.r) * A b.d j else A i j
  else
    if j ∈ b.body then A i j - (A b.r j / A b.r b.d) * A i b.d else A i j

def run (A : Table F) (bs : List Batch) := bs.foldl graft A

theorem clears (A : Table F) (b : Batch) (pivot : get A b.row b.r b.d ≠ 0)
    (j : Nat) (m : j ∈ b.body) : get (graft A b) b.row b.r j = 0 := by
  cases row : b.row <;> simp [get,graft,row,m] at *
  all_goals
    have := Field.mul_inv_cancel pivot
    rw [Field.div_eq_mul_inv]
    grind

theorem fixed (A : Table F) (bs : List Batch) (row : Bool) (i j : Nat)
    (left : i ∉ cells bs) (right : j ∉ cells bs) : get (run A bs) row i j = get A row i j := by
  induction bs generalizing A with
  | nil => rfl
  | cons b bs ih =>
    change i ∉ (b.d::b.body) ++ cells bs at left
    change j ∉ (b.d::b.body) ++ cells bs at right
    have ni : i ∉ b.body :=
      fun m => left (List.mem_append_left _ (List.mem_cons_of_mem _ m))
    have nj : j ∉ b.body :=
      fun m => right (List.mem_append_left _ (List.mem_cons_of_mem _ m))
    change get (run (graft A b) bs) row i j = _
    rw [ih _ (fun m => left (List.mem_append_right _ m))
      (fun m => right (List.mem_append_right _ m))]
    cases row <;> simp [get,graft,ni,nj]

theorem inert (A : Table F) (b : Batch)
    (zero : ∀ i ∈ b.body, get A b.row b.r i = 0) : graft A b = A := by
  funext i j
  cases y : b.row
  · by_cases m : j ∈ b.body
    · have z : A b.r j = 0 := by simpa [get,y] using zero j m
      simp [graft,y,m,z,Field.div_eq_mul_inv]
      grind
    simp [graft,y,m]
  · by_cases m : i ∈ b.body
    · have z : A i b.r = 0 := by simpa [get,y] using zero i m
      simp [graft,y,m,z,Field.div_eq_mul_inv]
      grind
    simp [graft,y,m]


variable [IntModule Q] {g : Frame Nat Nat Q} {A : Table F}

/-- On intervals of fixed units, every sender has been discovered by
the time it acts. The pivot is nonzero in the matrix at that time. -/
inductive Taken (g : Frame Nat Nat Q) (owner : Nat → Nat) :
    List Nat → Table F → List Batch → Prop where
  | nil (seen : List Nat) (A : Table F) : Taken g owner seen A []
  | next {seen : List Nat} {A : Table F} {b : Batch} {bs : List Batch}
      (prior : owner b.r ∈ seen)
      (positive : g.role b.r = .plus)
      (negative : g.role b.d = .minus)
      (pivot : get A b.row b.r b.d ≠ 0)
      (tight : g.h b.r + g.h b.d = 0)
      (tail : Taken g owner (owner b.d::seen) (graft A b) bs) :
      Taken g owner seen A (b::bs)

theorem facts (h : Taken g owner seen A bs) (b : Batch) (m : b ∈ bs) :
    g.role b.r = .plus ∧ g.role b.d = .minus ∧ g.h b.r + g.h b.d = 0 := by
  induction h with
  | nil => simp at m
  | next prior pos neg nz tight tail ih =>
    rcases List.mem_cons.mp m with rfl|p
    · exact ⟨pos,neg,tight⟩
    exact ih p

/-- The whole cleared strip survives all later grafts. Neither its
sender nor its target can belong to a later recipient unit. -/
theorem normalized (h : Visits n owner seen bs) (t : Taken g owner seen A bs)
    (b : Batch) (m : b ∈ bs) (j : Nat) (hj : j ∈ b.body) :
    get (run A bs) b.row b.r j = 0 := by
  induction t with
  | nil => simp at m
  | @next seen A p ps prior _ _ pivot _ tail ih =>
    cases h with
    | next _ _ localAttr _ later =>
      change get (run (graft A p) ps) b.row b.r j = 0
      rcases List.mem_cons.mp m with e|laterMem
      · subst b
        have other := (coordinate later).2
        rw [fixed _ _ _ _ _
          (fun mem => (other _ mem).2 (List.mem_cons_of_mem _ prior))
          (fun mem => (other _ mem).2 (List.mem_cons.mpr (.inl (localAttr _ hj))))]
        exact clears _ _ pivot _ hj
      exact ih later laterMem

def SameRecipients (bs cs : List Batch) :=
  ∀ c ∈ cs, ∃ b ∈ bs, b.row = c.row ∧ b.d = c.d ∧ c.body ⊆ b.body

/-- The later graft must have the very same parent as the old one.
This uses the old price chart, without a chart at the new time. -/
theorem same_parent (chart : Unique g) (δ : Q) (b c : Batch) (same : b.d = c.d)
    (pos : g.role b.r = .plus) (neg : g.role b.d = .minus)
    (old : g.h b.r + g.h b.d = 0) (send : g.role c.r = .plus)
    (new : (advance g δ).h c.r + (advance g δ).h c.d = 0) : b.r = c.r := by
  have dn : g.role c.d = .minus := same ▸ neg
  simp only [advance,send,dn,move] at new
  apply chart _ _ pos send
  rw [same] at old
  grind

theorem repeat_inert {owner' : Nat → Nat} {seen' : List Nat} {cs : List Batch}
    (chart : Unique g) (δ : Q) (h : Visits n owner seen bs)
    (t : Taken g owner seen A bs) (same : SameRecipients bs cs)
    (new : Taken (advance g δ) owner' seen' (run A bs) cs) :
    run (run A bs) cs = run A bs := by
  induction cs generalizing seen' with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨b,hb,row,d,targets⟩ := same c List.mem_cons_self
    obtain ⟨pos,neg,tie⟩ := facts t _ hb
    obtain ⟨send,_,tight⟩ := facts new c List.mem_cons_self
    have r := same_parent chart δ b c d pos neg tie send tight
    have nop := inert (run A bs) c (fun i hi => by
      rw [←row,←r]; exact normalized h t b hb i (targets hi))
    cases new with
    | next _ _ _ _ _ tail =>
      rw [nop] at tail
      change run (graft (run A bs) c) cs = _
      rw [nop]
      exact ih (fun _ m => same _ (List.mem_cons_of_mem _ m)) tail

#print axioms small
#print axioms disjoint
#print axioms pass
#print axioms passes
#print axioms coordinate
#print axioms charge
#print axioms clears
#print axioms fixed
#print axioms inert
#print axioms facts
#print axioms normalized
#print axioms same_parent
#print axioms repeat_inert
end FiveRoundsWork
