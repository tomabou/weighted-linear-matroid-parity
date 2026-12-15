import ParityBare

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Only the restriction of a cut to the live axes matters for feasibility
and for matching a path on those axes. The ambient cut can therefore
reserve fresh names, as long as its restriction is left unchanged.
-/
namespace RouteDual
open Lean.Grind ParityExplore ParityCode ParityBR ParityBud ParitySenderTrack
  ParitySenderPair ParitySenderCuts

variable {F P Q : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {p : Panel F Q} {s : Nat → Nat → Bool} {L D E : List Nat} {i j k : Nat}

def graph (p : Panel F Q) (s : Nat → Nat → Bool) : Graph Nat :=
  ⟨p.graph.edge,fun c => ∃ k ∈ p.dual.cs, 0 < p.dual.q k ∧ c = (fun i => s k i = true)⟩

def Agree (p : Panel F Q) (s : Nat → Nat → Bool) : Prop :=
  ∀ k ∈ p.dual.cs, ∀ i ∈ axis p, s k i = p.dual.S k i

theorem count (a : Agree p s) (sub : L ⊆ axis p) (hk : k ∈ p.dual.cs) :
    pop (s k) L = pop (p.dual.S k) L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [pop,pop,a _ hk x (sub List.mem_cons_self),ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))]

theorem distance (a : Agree p s) (hi : i ∈ axis p) (hj : j ∈ axis p) :
    sep s p.dual.q p.dual.cs i j = sep p.dual.S p.dual.q p.dual.cs i j := by
  suffices ∀ xs : List Nat, xs ⊆ p.dual.cs →
      sep s p.dual.q xs i j = sep p.dual.S p.dual.q xs i j from this _ (fun _ h => h)
  intro xs sub
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := sub List.mem_cons_self
    rw [sep,sep,a _ hx i hi,a _ hx j hj,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]

theorem endpoints (h : ParityNonzero.edge p.M (X p) (Y p) i j) :
    i ∈ axis p ∧ j ∈ axis p := by
  rcases h with ⟨l,r,_⟩|⟨r,l,_⟩
  · exact ⟨List.mem_append_left _ l,List.mem_append_right _ r⟩
  · exact ⟨List.mem_append_right _ l,List.mem_append_left _ r⟩

theorem support (d : (p.D++p.U).Perm D) (e : (p.E++p.W).Perm E) (i j : Nat) :
    ParityNonzero.edge p.M (p.B++D) (p.N++E) i j ↔ ParityNonzero.edge p.M (X p) (Y p) i j := by
  simp only [ParityNonzero.edge,X,Y,List.mem_append,d.mem_iff,e.mem_iff]

def dual (a : Agree p s) {D E : List Nat} (d : (p.D++p.U).Perm D) (e : (p.E++p.W).Perm E) :
    ParityTight.Dual (graph p s) (ParityNonzero.edge p.M (p.B++D) (p.N++E)) Nat Q := by
  refine ⟨p.dual.h,s,p.dual.q,p.dual.cs,p.dual.nonneg,?_,?_,fun _ => Iff.rfl⟩
  · intro i j ed
    have h := (support d e _ _).mp ed
    have z := endpoints h
    rw [distance a z.1 z.2]
    exact p.dual.feasible _ _ h
  · intro i j
    rw [support d e i j]
    change p.graph.edge i j ↔ _
    rw [p.dual.edge]
    apply and_congr_right
    intro h
    have z := endpoints (p:=p) h
    rw [distance a z.1 z.2]

theorem matched (a : Agree p s) (sub : L ⊆ axis p) {m : Nat → Nat} :
    Match p.graph (fun i => i ∈ L) m ↔ Match (graph p s) (fun i => i ∈ L) m := by
  constructor
  · intro h
    refine ⟨h.maps,h.inv,h.non,h.edge,?_⟩
    rintro _ ⟨k,hk,pos,rfl⟩ i j ⟨li,ci,mi⟩ ⟨lj,cj,mj⟩
    rw [a _ hk _ (sub li)] at ci
    rw [a _ hk _ (sub lj)] at cj
    dsimp only at mi mj
    rw [a _ hk _ (sub (h.maps i li))] at mi
    rw [a _ hk _ (sub (h.maps j lj))] at mj
    exact h.tight _ ((p.dual.pos _).mpr ⟨k,hk,pos,rfl⟩) i j ⟨li,ci,mi⟩ ⟨lj,cj,mj⟩
  · intro h
    refine ⟨h.maps,h.inv,h.non,h.edge,?_⟩
    intro c hc i j
    obtain ⟨k,hk,pos,rfl⟩ := (p.dual.pos _).mp hc
    rintro ⟨li,ci,mi⟩ ⟨lj,cj,mj⟩
    rw [←a _ hk _ (sub li)] at ci
    rw [←a _ hk _ (sub lj)] at cj
    dsimp only at mi mj
    rw [←a _ hk _ (sub (h.maps i li))] at mi
    rw [←a _ hk _ (sub (h.maps j lj))] at mj
    exact h.tight _ ⟨k,hk,pos,rfl⟩ i j ⟨li,ci,mi⟩ ⟨lj,cj,mj⟩

theorem unique (a : Agree p s) (sub : L ⊆ axis p) (m : Unique p.graph (fun i => i ∈ L)) :
    Unique (graph p s) (fun i => i ∈ L) := by
  obtain ⟨f,h,z⟩ := m
  exact ⟨f,(matched a sub).mp h,fun n g => z n ((matched a sub).mpr g)⟩

variable [DecidableEq F] [DecidableEq Q] {u : Input F P} {x y : Nat}

theorem odd (a : Agree p s) (v : Valid u p) (f : meet p = some (x,y))
    (diff : root p.units x ≠ root p.units y) (sub : path p.atlas x y ⊆ axis p)
    (hk : k ∈ p.dual.cs) (pos : 0 < p.dual.q k) :
    Odd (s k) (path p.atlas x y) := by
  have h := ParitySenderScan.found _ _ (dis v) f
  unfold Odd
  rw [count a sub hk]
  exact oddPath h.1.2.1 h.1.2.2 diff v.loc v.marks ((p.dual.pos _).mpr ⟨k,hk,pos,rfl⟩)

#print axioms count
#print axioms distance
#print axioms endpoints
#print axioms support
#print axioms matched
#print axioms unique
#print axioms odd
end RouteDual
