import PortChartLogicalPath

/-!
Logical labels have different raw slots even across opposite sides.
This is stronger than injectivity of a (side,slot) pair. Initially the
inverse is the identity; each successful pivot updates it by a single
transposition. No inverse is used by the program. It witnesses that
unique support on logical labels transfers to unique physical support.
-/
namespace PortSlotBijection
open Lean.Grind PortChart PortChart.Logical
open FiveStore (Mat)
open ParityInit (Table)
open StencilPivotQueue (Pairs)
open ParityNonzero (Only Pair)

def slot (S : Labels) (i : Nat) := (S i).slot

def Disjoint (S : Labels) := ∃ inv : Nat→Nat, ∀ i, inv (slot S i)=i

def swap (a b k : Nat) := if k=a then b else if k=b then a else k

variable {S : Labels} {i j n : Nat} {R C E rs : List Nat} {inv f : Nat→Nat}

theorem swap_inv (a b k : Nat) : swap a b (swap a b k)=k := by
  by_cases x : k=a
  · subst k
    by_cases y : b=a <;> simp [swap,y]
  by_cases y : k=b
  · subst k
    simp [swap,x]
  simp [swap,x,y]

theorem start (B : List Nat) : Disjoint (initial B) := ⟨id,fun _ => rfl⟩

theorem injective (h : Disjoint S) (eq : slot S i=slot S j) : i=j := by
  obtain ⟨k,r⟩ := h
  exact (r i).symm.trans ((congrArg k eq).trans (r j))

theorem mapped (h : Disjoint S) (nd : (R++C).Nodup) :
    (R.map (slot S)++C.map (slot S)).Nodup := by
  rw [← List.map_append]
  exact List.Pairwise.map _ (fun _ _ ne e => ne (injective h e)) nd

theorem mem (h : Disjoint S) : slot S i∈R.map (slot S) ↔ i∈R := by
  refine ⟨fun v => ?_,List.mem_map_of_mem⟩
  obtain ⟨k,p,e⟩ := List.mem_map.mp v
  exact injective h e ▸ p

theorem change (h : Disjoint S) (p : (S i).row=true) (q : (S j).row=false) (k : Nat) :
    slot (switchAll S (slot S i) (slot S j)) k = swap (slot S i) (slot S j) (slot S k) := by
  by_cases r : slot S k=slot S i
  · have e := injective h r
    subst k
    simp [switchAll,Position.switch,slot,swap,p]
  by_cases s : slot S k=slot S j
  · have e := injective h s
    subst k
    unfold slot at r
    simp [switchAll,Position.switch,slot,swap,q,r]
  unfold slot at r s
  cases z : (S k).row <;> simp [switchAll,Position.switch,slot,swap,r,s,z]

theorem advance (h : Disjoint S) (p : (S i).row=true) (q : (S j).row=false) :
    Disjoint (switchAll S (slot S i) (slot S j)) := by
  obtain ⟨k,r⟩ := h
  refine ⟨fun a => k (swap (slot S i) (slot S j) a),?_⟩
  intro l
  simp only [change ⟨k,r⟩ p q,swap_inv,r]

variable {F : Type} [Field F] {A M : Mat F} {Q Q' : Table Nat F} {xs : Pairs}

theorem travel_safe (h : Disjoint S) (im : Image A rs E n M S Q)
    (p : Path S Q xs Q') : Disjoint (travel S xs) := by
  induction p generalizing M with
  | nil => exact h
  | cons row col nz tail ih =>
    exact ih (advance h (im.row _ row) (im.col _ col)) (im.advance row col nz)

def push (S : Labels) (inv f : Nat→Nat) (p : Nat) := slot S (f (inv p))
def pull (S : Labels) (inv g : Nat→Nat) (p : Nat) := inv (g (slot S p))

theorem push_ok (im : Image A rs E n M S Q) (r : ∀ i, inv (slot S i)=i)
    (row : R⊆Q.B) (col : C⊆Q.N) (p : Pair Q.M R C f) :
    Pair M (R.map (slot S)) (C.map (slot S)) (push S inv f) := by
  constructor
  · intro a ha
    obtain ⟨i,v,rfl⟩ := List.mem_map.mp ha
    obtain ⟨m,e,d⟩ := p.row i v
    simp only [push,r,e]
    refine ⟨List.mem_map_of_mem m,True.intro,?_⟩
    rw [slot,slot,im.data _ (row v) _ (col m)]
    exact d
  intro a ha
  obtain ⟨i,v,rfl⟩ := List.mem_map.mp ha
  obtain ⟨m,e⟩ := p.col i v
  simp only [push,r,e]
  exact ⟨List.mem_map_of_mem m,True.intro⟩

theorem pull_ok {g : Nat→Nat} (im : Image A rs E n M S Q) (r : ∀ i, inv (slot S i)=i)
    (row : R⊆Q.B) (col : C⊆Q.N)
    (p : Pair M (R.map (slot S)) (C.map (slot S)) g) :
    Pair Q.M R C (pull S inv g) := by
  constructor
  · intro i v
    obtain ⟨m,e,d⟩ := p.row _ (List.mem_map_of_mem v)
    obtain ⟨j,w,a⟩ := List.mem_map.mp m
    rw [← a] at e d
    simp only [pull,←a,r,e]
    rw [slot,slot,im.data _ (row v) _ (col w)] at d
    exact ⟨w,True.intro,d⟩
  intro j v
  obtain ⟨m,e⟩ := p.col _ (List.mem_map_of_mem v)
  obtain ⟨i,w,a⟩ := List.mem_map.mp m
  rw [← a] at e
  simp only [pull,←a,r,e]
  exact ⟨w,True.intro⟩

theorem transport (h : Disjoint S) (im : Image A rs E n M S Q)
    (row : R⊆Q.B) (col : C⊆Q.N) (p : Only Q.M R C f) :
    ∃ g, Only M (R.map (slot S)) (C.map (slot S)) g := by
  obtain ⟨k,r⟩ := h
  refine ⟨push S k f,push_ok im r row col p.1,?_⟩
  intro g hg a ha
  obtain ⟨i,v,rfl⟩ := List.mem_map.mp ha
  have e := p.2 _ (pull_ok im r row col hg) i v
  obtain ⟨j,_,eq⟩ := List.mem_map.mp (hg.row _ (List.mem_map_of_mem v)).1
  rw [pull,← eq,r] at e
  rw [push,r,←e,eq]

#print axioms travel_safe
#print axioms transport
end PortSlotBijection
