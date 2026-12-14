import ParityHunt
import ParityPriceRun

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Allocate actual fresh tips and buds for all touched singleton source
cuts on a real path. It is unnecessary to assume an empty cut family. -/
namespace ParityBare
open Lean.Grind ParityExplore ParityCode ParityBridge ParityPad ParityBud
  ParitySenderTrack ParitySenderPair ParityCollision ParityHunt ParitySenderCuts
  ParityLayout ParityConnectGate ParityPeelPass ParityDefect ParityInvariantCuts
  ParityInvariantPrice ParityUnperturb

def stay (B L : List Nat) := B.filter fun x => decide (x ∉ L)
def take (B L : List Nat) := B.filter fun x => decide (x ∈ L)
def swap (B N L : List Nat) := stay B L ++ take N L

theorem split (B L : List Nat) : B.Perm (stay B L ++ take B L) := by
  simpa only [stay,take,decide_not,Bool.not_not] using
    filter_split B (fun i => decide (i ∉ L))

theorem live (B N L : List Nat) : (swap B N L ++ swap N B L).Perm (B++N) := by
  have m : (take N L ++ take B L).Perm (take B L ++ take N L) := List.perm_append_comm
  exact (grouping _ _ _ _).trans ((m.append_left _).trans
    ((grouping _ _ _ _).symm.trans ((split B L).append (split N L)).symm))

theorem parts {B N L : List Nat} (a : L ⊆ B++N) (b : (B++N).Nodup) (c : L.Nodup) :
    L.Perm (take B L ++ take N L) := by
  have nd : (take B L ++ take N L).Nodup := by
    unfold take
    rw [←List.filter_append]
    exact b.filter _
  apply ParityInitBest.rearrange c nd
  intro i
  have f : i ∈ L → i ∈ B ∨ i ∈ N := fun h => List.mem_append.mp (a h)
  simp only [take,List.mem_append,List.mem_filter,decide_eq_true_eq]
  grind

def cut (n k x : Nat) := decide (x/2 = k ∨ x = 2*n+2*k)
def door (n k : Nat) : Gate Nat :=
  ⟨2*n+2*k,2*n+2*k+1,true,(if n = 0 then (fun x => decide (x=2*n+2*k)) else cut n k),
    by split <;> simp [cut],by split <;> simp [cut] <;> omega⟩

variable {n : Nat} {ks : List Nat}
theorem apart {x i j : Nat} (a : i < n) (b : j < n)
    (l : cut n i x = true) (r : cut n j x = true) : i=j := by
  simp only [cut,decide_eq_true_eq] at l r
  omega

theorem privateDoor (small : ∀ k ∈ ks, k < n) {i : Nat} (hi : i ∈ ks) :
    Ports (cut n) ks (door n) i := by
  have np := small i hi
  refine ⟨hi,?_,?_⟩
  · simp [ParityPeelPass.inside,door,show n ≠ 0 by omega]
  intro k hk ne
  have := small k hk
  simp only [door,cut]
  apply decide_eq_decide.mpr
  omega

theorem lam (small : ∀ k ∈ ks, k < n) : Laminar (cut n) ks := by
  intro i a j b
  by_cases h : i=j
  · subst j; exact .inl (fun _ e => e)
  exact .inr (.inr (fun x l => Bool.eq_false_iff.mpr
    (fun r => h (apart (small _ a) (small _ b) l r))))

theorem fresh {L : List Nat} (a : L.Nodup) (b : ∀ i ∈ L, i/2 < n) (c : ks.Nodup) :
    (L++(((ks.map (door n)).map Gate.col)++((ks.map (door n)).map Gate.row))).Nodup := by
  have left : ((ks.map (door n)).map Gate.col).Nodup := by
    rw [List.map_map,List.Nodup,List.pairwise_map]
    exact c.imp (fun {x y} ne => by simp [door]; omega)
  have right : ((ks.map (door n)).map Gate.row).Nodup := by
    rw [List.map_map,List.Nodup,List.pairwise_map]
    exact c.imp (fun {x y} ne => by simp [door]; omega)
  rw [List.nodup_append,List.nodup_append]
  refine ⟨a,⟨left,right,?_⟩,?_⟩
  · simp only [List.map_map,List.mem_map,Function.comp_apply,door]
    grind
  · simp only [List.mem_append,List.map_map,List.mem_map,Function.comp_apply,door]
    grind

variable {F P Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] {u : Input F P} {p : Panel F Q} {x y : Nat}

structure Plain (u : Input F P) (p : Panel F Q) : Prop where
  d : p.D = []
  e : p.E = []
  l : p.U = []
  r : p.W = []
  nd : p.dual.cs.Nodup
  cuts : p.dual.S = cut (ParityPriceDigits.count u)
  active : ∀ k ∈ p.dual.cs, k < ParityPriceDigits.count u ∧ single p.B (pair k) = true

def visited (p : Panel F Q) (L : List Nat) [DecidableLE Q] :=
  p.dual.cs.filter (fun i => decide (¬ p.dual.q i ≤ 0 ∧ pop (p.dual.S i) L ≠ 0))

variable [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q]

def layout (h : Plain u p) (v : Valid u p) (f : meet p = some (x,y))
    (diff : root p.units x ≠ root p.units y)
    (sub : path p.atlas x y ⊆ ends (lines u)) :
    Transfer p x y (swap p.B p.N (path p.atlas x y)) := by
  let L := path p.atlas x y
  let n := ParityPriceDigits.count u
  let ks := visited p L
  have nd := v.part.nodup_iff.mp (ParityPad.nd u)
  have strong := ParitySenderScan.found _ _ (dis v) f
  have ndL := (ap3 strong.1.2.1 strong.1.2.2 diff strong.2.1 v.loc).1
  have pr : L.Perm ((take p.B L++p.U)++(take p.N L++p.W)) := by
    rw [h.l,h.r,List.append_nil,List.append_nil]
    exact parts (List.Subset.trans sub v.part.subset) nd ndL
  have small : ∀ k ∈ p.dual.cs, k < n := fun k m => (h.active k m).1
  have kn : ks.Nodup := h.nd.filter _
  refine ⟨swap p.N p.B L,stay p.B L,take p.B L,take p.N L,[],ks,door n,?_,pr⟩
  refine ⟨⟨split _ _,.refl _,live _ _ _,fun _ m => (List.mem_filter.mp m).1,by rw [h.l,h.r],?_⟩,
    h.d.symm,h.e.symm,?_,?_,.nil,?_,by simp,?_,by simp,by simp⟩
  · rw [h.d,h.e,h.l,h.r]
    simp only [List.append_nil]
    exact fresh nd (fun _ m => ParityPriceDigits.axis u _ (v.part.mem_iff.mpr m)) kn
  · rw [h.cuts]; exact lam small
  · rw [h.cuts,List.nil_append]
    exact fun _ m => privateDoor small (List.mem_filter.mp m).1
  · rw [h.cuts]
    apply List.Pairwise.imp_of_mem _ kn
    intro i j mi mj ne below
    have b := below (2*j) (by simp [cut])
    simp only [cut,decide_eq_true_eq] at b
    have := small j (List.mem_filter.mp mj).1
    omega
  · intro k
    rw [←pop_perm _ pr]
    simp only [ks,visited,List.mem_filter,decide_eq_true_eq]
    grind

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {π : Forget Q P}

theorem history (h : Plain u p) (v : Valid u p) (f : meet p = some (x,y))
    (diff : root p.units x ≠ root p.units y)
    (sub : path p.atlas x y ⊆ ends (lines u)) (w : Ledger u sc π p.B p.N p.M p.dual.h) :
    ParityInvariant.Trace u sc π (exchange v f diff (layout h v f diff sub)) := by
  refine ⟨w,⟨h.nd,?_,?_⟩,?_⟩
  · intro k _
    change Cut u (p.dual.S k)
    rw [h.cuts]
    refine .change (.real k) ?_
    intro i hi
    have := ParityPriceDigits.axis u i hi
    simp only [cut,decide_eq_decide]
    omega
  · intro k hk _
    obtain ⟨a,b⟩ := h.active _ hk
    refine .inr (.inr ⟨pair k,?_,b,?_⟩)
    · rw [ParityPriceDigits.listed]
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr a,rfl⟩
    · change p.dual.S k (pair k).1 = true
      rw [h.cuts]
      simp [cut,ParityCode.pair]
  · intro k h
    simp [exchange,layout] at h

#print axioms split
#print axioms live
#print axioms parts
#print axioms apart
#print axioms privateDoor
#print axioms lam
#print axioms fresh
#print axioms history
end ParityBare
