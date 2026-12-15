import ParityProgress
import ParityShieldPort
import ParityShieldDet

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A dual update forces persistence of a balanced path witness. There
is no need to assume that the deleted vertex belongs to the source
unit of the selected source endpoint. -/
namespace ParityProgressWitness
open Lean.Grind ParityLayout ParityBridge ParityBud ParityOptimal ParityShieldTerm
  ParityDefect ParityProgressShape ParityProgressSlope ParityShieldPort ParityShieldDet
variable {V K F P : Type} {G : Pairs V} {B : List V} {f : V → Bool} {v : V}
  {S : K → V → Bool} {q q' : K → P} {cs ds us zs : List K} {a a' : V → P}
  {t : K → V × V} [IntModule P] {δ : P} {xs ys vs ws : List V}

def height (S : K → V → Bool) (cs : List K) (a : V → P) (q : K → P) (v : V) :=
  a v - depth S q cs v

def extra (S : K → V → Bool) (q : K → P) (v : V) (vs : List V) : List K → P
  | [] => 0
  | k::ks => (if S k v = true ∧ pop (S k) vs % 2 = 0 then q k else 0) + extra S q v vs ks

theorem floor_remove (S : K → V → Bool) (q : K → P) (cs : List K)
    (p : (v::ws).Perm vs) :
    floorCost S q cs ws + depth S q cs v =
      floorCost S q cs vs + extra S q v vs cs + extra S q v vs cs := by
  induction cs with
  | nil => simp only [floorCost,depth,extra]; grind
  | cons k ks ih =>
    have mod := pop_perm (S k) p
    rw [pop] at mod
    rw [floorCost,depth,floorCost,extra]
    rcases (show pop (S k) ws % 2 = 0 ∨ pop (S k) ws % 2 = 1 by omega) with e|e <;>
      cases h : S k v <;> simp only [h,Bool.toNat_true,Bool.toNat_false] at mod <;>
      rw [e,←mod] <;>
      simp only [Nat.add_mod,Nat.one_mod,e,Nat.zero_add,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod,Bool.false_eq_true,↓reduceIte,true_and,false_and,
        copies] <;> grind

theorem remove (S : K → V → Bool) (cs : List K) (a : V → P) (q : K → P)
    (p : (v::ws).Perm vs) :
    gap S cs a q ws + height S cs a q v + extra S q v vs cs + extra S q v vs cs =
      gap S cs a q vs := by
  have lo := floor_remove S q cs p
  have pr := price_perm a p
  rw [show price a (v::ws) = a v + price a ws from rfl] at pr
  unfold gap height
  grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem extras (v : V)
    (move : ∀ k ∈ cs, pop (S k) vs % 2 = 0 → q k ≤ q' k) :
    extra S q v vs cs ≤ extra S q' v vs cs := by
  induction cs with
  | nil => rw [extra,extra]; grind
  | cons k ks ih =>
    rw [extra,extra]
    refine OrderedAdd.add_le_add ?_ (ih (fun _ h => move _ (List.mem_cons_of_mem _ h)))
    split
    · rename_i h
      exact move k List.mem_cons_self h.2
    · grind

theorem force (h : gap S cs a' q' vs + δ = gap S cs a q vs)
    (move : ∀ k ∈ cs, pop (S k) vs % 2 = 0 → q k ≤ q' k)
    (p : (v::ws).Perm vs) (balanced : gap S cs a q ws = 0)
    (safe : 0 ≤ gap S cs a' q' ws)
    (speed : height S cs a q v - δ ≤ height S cs a' q' v) :
    height S cs a' q' v = height S cs a q v - δ ∧
      gap S cs a' q' ws = 0 ∧ extra S q v vs cs = extra S q' v vs cs := by
  have lhs := remove S cs a q p
  have rhs := remove S cs a' q' p
  have lo := extras v move
  grind

variable [Field F] {M N : V → V → F}

theorem preserves (det : minor M xs ys ≠ 0)
    (bal : gap S cs a q (xs++ys) = 0) (nn : ∀ k ∈ cs, 0 ≤ q k)
    (df : ∀ i j, M i j ≠ 0 → sep S q cs i j ≤ a i + a j)
    (df' : ∀ i j, N i j ≠ 0 → sep S q cs i j ≤ a i + a j)
    (tight : ∀ i j, sep S q cs i j = a i + a j → N i j = M i j) :
    minor N xs ys ≠ 0 := by
  unfold gap at bal
  have eq : price a (xs++ys) = floorCost S q cs (xs++ys) := by grind
  have same (T : V → V → F) (ht : ∀ i j, T i j ≠ 0 → sep S q cs i j ≤ a i + a j)
      (es : Pairs V) (h : Uses T xs ys es) :
      ∀ e ∈ es, N e.1 e.2 = M e.1 e.2 := by
    have f := (saturated nn eq h.1 (fun e he => ht _ _ (h.2.2 _ he))).1
    exact fun e he => tight _ _ (f e he)
  rw [transfer (N:=M) (fun es h => h.elim (same N df' es) (same M df es))]
  exact det

variable [DecidableEq V]

structure Path (G : Pairs V) (B : List V) (ds : List K) (t : K → V × V)
    (f : V → Bool) (v : V) (xs ys : List V) : Prop where
  lines : ∀ e ∈ G, one f e = true → single B e = true
  sub : ∀ e ∈ G, f e.1 = true → f e.2 = true → single B e = false
  source : (G.filter (one f)).length = 1
  order : (v::(xs++ys)).Perm (panel G (ds.map t) f)

theorem persist (w : Path G B ds t f v xs ys)
    (z : Motion G B S ds us zs t a a' q q' δ) (step : 0 ≤ δ)
    (det : minor M xs ys ≠ 0) (balanced : gap S (ds++us++zs) a q (xs++ys) = 0)
    (speed : height S (ds++us++zs) a q v - δ ≤ height S (ds++us++zs) a' q' v)
    (nn : ∀ k ∈ ds++us++zs, 0 ≤ q' k)
    (df : ∀ i j, M i j ≠ 0 → sep S q' (ds++us++zs) i j ≤ a' i + a' j) :
    height S (ds++us++zs) a' q' v = height S (ds++us++zs) a q v - δ ∧
      gap S (ds++us++zs) a' q' (xs++ys) = 0 := by
  have h := slope z w.lines w.sub
  dsimp only at h
  rw [w.source,copies,copies,show δ + 0 = δ by grind] at h
  have move : ∀ k ∈ ds++us++zs, pop (S k) (panel G (ds.map t) f) % 2 = 0 → q k ≤ q' k := by
    intro k hk even
    rcases List.mem_append.mp hk with m|m
    · rcases List.mem_append.mp m with b|b
      · have := normal_odd z w.lines k b
        omega
      · rw [z.raise _ b]
        grind
    · rw [z.held _ m]
      grind
  have low := bound (.refl _) det nn df
  obtain ⟨sp,bl,_⟩ := force h move w.order balanced low speed
  exact ⟨sp,bl⟩

#print axioms floor_remove
#print axioms remove
#print axioms extras
#print axioms force
#print axioms preserves
#print axioms persist
end ParityProgressWitness
