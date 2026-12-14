import Std

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Two finite parts of the forecast argument (Appendix B, C and E).

An occurrence identifier is a globally charged event, e.g. exposure or
cancellation of a specific child. Within one anchor's deadline list such
identifiers must be distinct. Lists for different anchors may overlap freely.
A simultaneous group is accounted for at its END. The coverage assumption
applies to every candidate due by that instant, including tied candidates.

A second, independent part tracks the actual donor selected from the flags
in the evolving state. A witness bit names one sufficient input when pulling
a requirement backwards. It is never inspected by the forward evaluator.
If the initial requirements lie in due payloads or a fixed set, the current
requested rows use only the shortened panel.

The model does not prove that a particular blossom forest produces such
lists, payments and backwards witnesses. Path restriction, the deadlines
from dual variables, and the legal switching of entrances belong to that
geometric part of the proof.
-/

namespace ParityForecast
variable {E T I R : Type}
section Deadline
variable [DecidableEq E]

/-- Distinct events can be charged against an unordered global ledger. -/
theorem distinct_cost {xs ledger : List E} (hn : xs.Nodup)
    (hc : ∀ e ∈ xs, e ∈ ledger) : xs.length ≤ ledger.length := by
  induction xs generalizing ledger with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    have hmem := hc x List.mem_cons_self
    have hp := List.length_pos_of_mem hmem
    have hsub : ∀ e ∈ xs, e ∈ ledger.erase x := by
      intro e he
      have ne : e ≠ x := fun h => hx (h ▸ he)
      exact (List.mem_erase_of_ne ne).mpr (hc e (List.mem_cons_of_mem _ he))
    have h := ih hxs hsub
    rw [List.length_erase_of_mem hmem] at h
    rw [List.length_cons]
    omega

/-- The next possible old ancestor is within the first k+1 entries if each
strictly nearer one is already accounted for. The ancestor need not be paid. -/
theorem frontier {xs ys ledger : List E} {e : E} {k : Nat}
    (hn : xs.Nodup) (hc : ∀ a ∈ xs, a ∈ ledger)
    (hk : ledger.length ≤ k) :
    e ∈ (xs ++ e :: ys).take (k+1) := by
  have h := distinct_cost hn hc
  rw [List.take_append, List.take_of_length_le (show xs.length ≤ k+1 by omega)]
  obtain ⟨r,hr⟩ : ∃ r, k+1-xs.length = r+1 := ⟨k-xs.length,by omega⟩
  rw [hr, List.take_succ_cons]
  exact List.mem_append.mpr (.inr List.mem_cons_self)

variable [LE T] [Std.IsPreorder T]
structure Covered (due : E → T) (now : T) (ledger xs : List E) : Prop where
  distinct : xs.Nodup
  ordered : xs.Pairwise (fun a b => due a ≤ due b)
  settled : ∀ a ∈ xs, due a ≤ now → a ∈ ledger

/-- Reaching a due event forces a distinct charge for every entry through it. -/
theorem through_cost {due : E → T} {now : T} {ledger xs ys : List E} {e : E}
    (h : Covered due now ledger (xs ++ e :: ys)) (he : due e ≤ now) :
    xs.length + 1 ≤ ledger.length := by
  obtain ⟨hn,ho,hc⟩ := h
  have hs : (xs ++ [e]).Nodup := by
    rw [show xs ++ e :: ys = (xs ++ [e]) ++ ys by simp] at hn
    exact (List.nodup_append.mp hn).1
  have hp := (List.pairwise_append.mp ho).2.2
  have ha : ∀ a ∈ xs ++ [e], a ∈ ledger := by
    intro a hmem
    rcases List.mem_append.mp hmem with hleft | hright
    · apply hc a (List.mem_append.mpr (.inl hleft))
      exact Std.IsPreorder.le_trans _ _ _ (hp a hleft e List.mem_cons_self) he
    · have ha : a = e := by simpa using hright
      subst a
      exact hc e (List.mem_append.mpr (.inr List.mem_cons_self)) he
  simpa using distinct_cost hs ha

theorem due_in_prefix {due : E → T} {now : T} {ledger xs : List E} {e : E} {k : Nat}
    (h : Covered due now ledger xs) (hk : ledger.length ≤ k)
    (hm : e ∈ xs) (he : due e ≤ now) : e ∈ xs.take k := by
  obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp hm
  have hle := through_cost h he
  rw [List.take_append, List.take_of_length_le (show before.length ≤ k by omega)]
  obtain ⟨r,hr⟩ : ∃ r, k-before.length = r+1 := ⟨k-before.length-1,by omega⟩
  rw [hr,List.take_succ_cons]
  exact List.mem_append.mpr (.inr List.mem_cons_self)

/-- The contrapositive also covers an arbitrarily large simultaneous group. -/
theorem overflow {due : E → T} {now : T} {ledger xs : List E} {e : E} {k : Nat}
    (h : Covered due now ledger xs) (hm : e ∈ xs) (he : due e ≤ now)
    (outside : e ∉ xs.take k) : k < ledger.length := by
  exact Nat.lt_of_not_le (fun hk => outside (due_in_prefix h hk hm he))

end Deadline

section Clock

open Lean.Grind
variable [IntModule T]

/-- The list is the current outer-to-inner chain of dual prices up to the
parent whose expansion exposes a child. A tick changes only the first price.
A zero-price release can repeat without increasing the time. No operation in
this datatype requires a lower bound on a positive time step. -/
inductive Drain (start : T) (orig : List T) : T → List T → Prop where
  | begin : Drain start orig start orig
  | tick {t q : T} {qs : List T} (h : Drain start orig t (q :: qs)) (δ : T) :
      Drain start orig (t+δ) ((q-δ) :: qs)
  | release {t : T} {qs : List T} (h : Drain start orig t (0 :: qs)) :
      Drain start orig t qs

theorem conservation {start now : T} {orig rest : List T}
    (h : Drain start orig now rest) :
    start + orig.sum = now + rest.sum := by
  induction h with
  | begin => rfl
  | tick _ _ ih =>
    rw [ih,List.sum_cons,List.sum_cons]
    grind
  | release _ ih =>
    rw [ih,List.sum_cons]
    grind

theorem exposure_time {start now : T} {orig : List T}
    (h : Drain start orig now []) :
    start + orig.sum = now := by
  have := conservation h
  rw [List.sum_nil] at this
  grind

variable [LE T] [LT T] [Std.IsLinearOrder T] [Std.LawfulOrderLT T] [OrderedAdd T]

/-- An event in a settled search bundle has either been paid (actual exposure
or cancellation), or its current outermost price is positive. All inner
prices are nonnegative. -/
def Accounted (start now : T) (orig : E → List T) (ledger : List E) (e : E) : Prop :=
    e ∈ ledger ∨ ∃ q qs, Drain start (orig e) now (q :: qs) ∧
                        0 < q ∧ (∀ r ∈ qs, 0 ≤ r)

theorem sum_nonneg {xs : List T} (h : ∀ q ∈ xs, 0 ≤ q) : 0 ≤ xs.sum := by
  induction xs with
  | nil => rw [List.sum_nil]; grind
  | cons q qs ih =>
    have hq := h q List.mem_cons_self
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [List.sum_cons]
    grind

theorem clock_covered {start now : T} {orig : E → List T}
    {ledger xs : List E} (hn : xs.Nodup)
    (hs : xs.Pairwise (fun a b => start + (orig a).sum ≤ start + (orig b).sum))
    (ha : ∀ e ∈ xs, Accounted start now orig ledger e) :
    Covered (fun a => start + (orig a).sum) now ledger xs := by
  refine ⟨hn, hs, ?_⟩
  intro a he hd
  rcases ha a he with hpaid | ⟨q,qs,h,qpos,qrest⟩
  · exact hpaid
  have hc := conservation h
  have hr := sum_nonneg qrest
  rw [List.sum_cons] at hc
  change start + (orig a).sum ≤ now at hd
  grind

variable [DecidableEq E]

/-- If the chain of x is exhausted at this boundary, all entries before x,
including simultaneous exposures or cancelled events, have distinct payments. -/
theorem exposure_rank {start now : T} {orig : E → List T}
    {ledger xs ys : List E} {x : E}
    (hn : (xs ++ x :: ys).Nodup)
    (hs : (xs ++ x :: ys).Pairwise
      (fun a b => start + (orig a).sum ≤ start + (orig b).sum))
    (ha : ∀ e ∈ xs ++ x :: ys, Accounted start now orig ledger e)
    (hd : Drain start (orig x) now []) :
    xs.length + 1 ≤ ledger.length := by
  apply through_cost (clock_covered hn hs ha)
  have he := exposure_time hd
  change start + (orig x).sum ≤ now
  rw [he]
  exact Std.IsPreorder.le_refl _

end Clock


def panel (free : List I) (payload : E → List I) (groups : List (List E)) (k : Nat) :=
  free ++ groups.flatMap (fun xs => (xs.take k).flatMap payload)

theorem pack_bound {A B : Type} (f : A → List B) (vs : List A) (c : Nat)
    (h : ∀ v, (f v).length ≤ c) :
    (vs.flatMap f).length ≤ vs.length * c := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h v
    omega

theorem width (free : List I) (payload : E → List I) (groups : List (List E))
    (k c : Nat) (h : ∀ e, (payload e).length ≤ c) :
    (panel free payload groups k).length ≤ free.length + groups.length * (k*c) := by
  unfold panel
  rw [List.length_append]
  apply Nat.add_le_add_left
  apply pack_bound
  intro vs
  apply Nat.le_trans (pack_bound payload (vs.take k) c h)
  apply Nat.mul_le_mul_right
  rw [List.length_take]
  exact Nat.min_le_left _ _

section Marks
variable [DecidableEq I] [Lean.Grind.CommRing R] [DecidableEq R]

structure Cell (R I : Type) where
  flag : Bool
  coeff : I → R

def Good (ps : List I) (x : Cell R I) : Prop :=
  x.flag = true ∧ ∀ j, j ∉ ps → x.coeff j = 0

def initial (ps : List I) (i : I) : Cell R I :=
  ⟨decide (i ∈ ps),fun j => if i = j then 1 else 0⟩

def choose (a b : Cell R I) : Cell R I := if a.flag then a else if b.flag then b else a

def Safe (ps : List I) (s : I → Cell R I) : Prop :=
  ∀ i, (s i).flag = true → Good ps (s i)

omit [DecidableEq R] in
theorem initial_safe (ps : List I) : Safe ps (initial (R:=R) ps) := by
  intro i hi
  refine ⟨hi, ?_⟩
  intro j hj
  have hp : i ∈ ps := of_decide_eq_true hi
  have ne : i ≠ j := fun e => hj (e ▸ hp)
  exact if_neg ne

def combine (a b : Cell R I) (c : R) : Cell R I :=
  if c = 0 then a else ⟨a.flag && b.flag, fun j => a.coeff j + c*b.coeff j⟩

inductive Op (I R : Type) where
  | pivot (out left right : I) (rightWitness : Bool)
  | shear (out donor : I) (c : R)

def dest : Op I R → I
  | .pivot out _ _ _ => out
  | .shear out _ _ => out

def value (s : I → Cell R I) : Op I R → Cell R I
  | .pivot _ a b _ => choose (s a) (s b)
  | .shear t b c => combine (s t) (s b) c

def step (s : I → Cell R I) (op : Op I R) (i : I) : Cell R I :=
  if i = dest op then value s op else s i

omit [DecidableEq I] in
theorem value_safe {ps : List I} {s : I → Cell R I} (h : Safe ps s)
    (op : Op I R) (hv : (value s op).flag = true) : Good ps (value s op) := by
  cases op with
  | pivot out a b w =>
    simp only [value,choose] at hv ⊢
    by_cases ha : (s a).flag = true
    · rw [if_pos ha]
      exact h a ha
    · rw [if_neg ha] at hv ⊢
      by_cases hb : (s b).flag = true
      · rw [if_pos hb]
        exact h b hb
      · rw [if_neg hb] at hv ⊢
        exact h a hv
  | shear out b c =>
    simp only [value,combine] at hv ⊢
    split
    · rename_i hz
      rw [if_pos hz] at hv
      exact h _ hv
    · rename_i hn
      rw [if_neg hn] at hv
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hv
      refine ⟨hv, ?_⟩
      intro j hj
      change (s out).coeff j + c * (s b).coeff j = 0
      rw [(h out ha).2 j hj,(h b hb).2 j hj]
      grind

theorem step_safe {ps : List I} {s : I → Cell R I} (h : Safe ps s)
    (op : Op I R) : Safe ps (step s op) := by
  intro i hi
  unfold step at hi ⊢
  split at hi <;> simp_all only [if_pos] <;>
    first | exact value_safe h op hi | exact h _ hi

/-- Only one specified branch, but both arguments of a nontrivial shear,
are sufficient. No mark bit is read by the backwards calculation. -/
def inputs : Op I R → List I
  | .pivot _ a b witness => [if witness then b else a]
  | .shear t b c => if c = 0 then [t] else [t,b]

def pull (op : Op I R) (i : I) := if i = dest op then inputs op else [i]

def needs : List (Op I R) → List I → List I
  | [],ys => ys
  | op :: ops,ys => (needs ops ys).flatMap (pull op)

def Marked (s : I → Cell R I) (targets : List I) : Prop :=
  ∀ i ∈ targets, (s i).flag = true

omit [DecidableEq I] in
theorem value_marked (s : I → Cell R I) (op : Op I R) (hm : Marked s (inputs op)) :
    (value s op).flag = true := by
  cases op with
  | pivot out a b w =>
    have hw := hm _ List.mem_cons_self
    change (s (if w then b else a)).flag = true at hw
    cases w <;> simp only [Bool.false_eq_true, if_true, if_false] at hw
    · simp [value,choose,hw]
    · by_cases ha : (s a).flag = true <;> simp [value,choose,ha,hw]
  | shear out b c =>
    by_cases hz : c = 0
    · simp only [inputs,hz,if_true] at hm
      simpa [value,combine,hz] using hm out List.mem_cons_self
    · simp only [inputs,if_neg hz] at hm
      have ht := hm out List.mem_cons_self
      have hb := hm b (by simp)
      simp [value,combine,hz,ht,hb]

theorem one_pull (s : I → Cell R I) (op : Op I R) (ys : List I)
    (hm : Marked s (ys.flatMap (pull op))) : Marked (step s op) ys := by
  intro y hy
  have h : Marked s (pull op y) :=
    fun i hi => hm i (List.mem_flatMap.mpr ⟨y,hy,hi⟩)
  unfold pull at h
  unfold step
  by_cases he : y = dest op
  · rw [if_pos he] at h ⊢
    exact value_marked s op h
  · rw [if_neg he] at h ⊢
    exact h y List.mem_cons_self

theorem trace_good {ps : List I} (ops : List (Op I R)) (ys : List I)
    (s : I → Cell R I) (hs : Safe ps s) (hm : Marked s (needs ops ys)) :
    ∀ y ∈ ys, Good ps ((ops.foldl step s) y) := by
  induction ops generalizing s with
  | nil => exact fun y hy => hs y (hm y hy)
  | cons op ops ih =>
    exact ih _ (step_safe hs op) (one_pull s op _ hm)

variable [DecidableEq E] [LE T] [Std.IsPreorder T]

/-- The ledger is shared by all anchors. There is no factor equal to their
number in the charge for a single cancelled exposure. -/
theorem forecast (due : E → T) (now : T) (ledger : List E)
    (groups : List (List E)) (free : List I) (payload : E → List I)
    (ops : List (Op I R)) (ys : List I) (k c : Nat)
    (hs : ∀ xs ∈ groups, Covered due now ledger xs)
    (hk : ledger.length ≤ k)
    (hc : ∀ e, (payload e).length ≤ c)
    (hn : ∀ i ∈ needs ops ys, i ∈ free ∨
          ∃ xs ∈ groups, ∃ e ∈ xs, due e ≤ now ∧ i ∈ payload e) :
    let ps := panel free payload groups k
    ps.length ≤ free.length + groups.length * (k*c) ∧
    ∀ y ∈ ys, Good ps ((ops.foldl step (initial ps)) y) := by
  refine ⟨width free payload groups k c hc, trace_good ops ys _ (initial_safe _) ?_⟩
  intro i hi
  apply decide_eq_true
  unfold panel
  rcases hn i hi with hf|⟨xs,hxs,e,he,hd,hp⟩
  · exact List.mem_append.mpr (.inl hf)
  · have htake := due_in_prefix (hs xs hxs) hk he hd
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨xs,hxs,List.mem_flatMap.mpr ⟨e,htake,hp⟩⟩))

end Marks

#print axioms distinct_cost
#print axioms frontier
#print axioms through_cost
#print axioms due_in_prefix
#print axioms overflow
#print axioms conservation
#print axioms exposure_time
#print axioms sum_nonneg
#print axioms clock_covered
#print axioms exposure_rank
#print axioms pack_bound
#print axioms width
#print axioms initial_safe
#print axioms value_safe
#print axioms step_safe
#print axioms value_marked
#print axioms one_pull
#print axioms trace_good
#print axioms forecast
end ParityForecast
