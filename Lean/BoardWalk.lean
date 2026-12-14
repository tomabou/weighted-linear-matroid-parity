import BoardTip
/-!
Alternating path reconstruction on exposed child ports. The inputs
are ordinary addresses, not an existential path or a reachability
oracle. The edge mate table is the matching of the stored BR4 route;
`pair` is the child-port involution. Their unmatched vertices are
respectively the previous gate and the previous tip.
-/
namespace BoardWalk

abbrev Legs := List (Nat × Nat)

def keys (key : Nat → Nat) (xs : Legs) := xs.map fun a => key a.1

inductive Route (valid hit : Nat → Nat → Prop) : Nat → Nat → Legs → Prop
  | one {x y} (v : valid x y) : Route valid hit x y [(x,y)]
  | step {x y z w tail} (v : valid x y) (edge : hit y z)
      (path : Route valid hit z w tail) : Route valid hit x w ((x,y)::tail)

def walk (pair mate : Nat → Nat) (tip : Nat) : Nat → Nat → Legs
  | 0, _ => []
  | n+1, x =>
    let y := pair x
    let z := mate y
    (x,y) :: (if z = tip then [] else walk pair mate tip n z)

structure Deck (L : List Nat) (key pair mate : Nat → Nat) (g t : Nat) : Prop where
  nd : L.Nodup
  start : g ∈ L
  finish : t ∈ L
  apart : g ≠ t
  line : ∀ i ∈ L, i ≠ t →
    pair i ∈ L ∧ pair i ≠ t ∧ i ≠ pair i ∧ pair (pair i) = i ∧ key (pair i) = key i
  only : ∀ i ∈ L, i ≠ t → ∀ j ∈ L, j ≠ t → key j = key i → j = i ∨ j = pair i
  edge : ∀ i ∈ L, i ≠ g →
    mate i ∈ L ∧ mate i ≠ g ∧ i ≠ mate i ∧ mate (mate i) = i

def Pass (L : List Nat) (pair : Nat → Nat) (t i j : Nat) := i ∈ L ∧ i ≠ t ∧ j = pair i
def Next (mate : Nat → Nat) (i j : Nat) := mate i = j

variable {L : List Nat} {key pair mate : Nat → Nat} {g t i j n w z : Nat} {xs ys : Legs}
  {valid hit alt arc : Nat → Nat → Prop}

namespace Route
theorem first (h : Route valid hit g w xs) : ∃ y, (g,y) ∈ xs ∧ valid g y := by
  cases h with
  | one v => exact ⟨_,List.mem_cons_self,v⟩
  | step v _ _ => exact ⟨_,List.mem_cons_self,v⟩

theorem last (h : Route valid hit g w xs) : ∃ x, (x,w) ∈ xs ∧ valid x w := by
  induction h with
  | one v => exact ⟨_,List.mem_cons_self,v⟩
  | step _ _ _ ih =>
    obtain ⟨x,m,v⟩ := ih
    exact ⟨x,List.mem_cons_of_mem _ m,v⟩

theorem member (h : Route valid hit g w xs) (m : (i,j) ∈ xs) : valid i j := by
  induction h with
  | one v => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact v
  | step v _ _ ih =>
    rcases List.mem_cons.mp m with e|n
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact v
    exact ih n

theorem narrow (h : Route valid hit g w xs)
    (unit : ∀ x y, valid x y → alt x y)
    (touch : ∀ x y a b, valid x y → valid a b → hit y a → arc y a) :
    Route alt arc g w xs := by
  induction h with
  | one v => exact .one (unit _ _ v)
  | step v e u ih =>
    obtain ⟨_,_,l⟩ := u.first
    exact .step (unit _ _ v) (touch _ _ _ _ v l e) ih

theorem append (h : Route valid hit g w xs)
    (a : hit w i) (b : valid i j) :
    Route valid hit g j (xs ++ [(i,j)]) := by
  induction h with
  | one v => exact .step v a (.one b)
  | step v e _ ih => exact .step v e (ih a)

def flipped (xs : Legs) := xs.reverse.map Prod.swap

theorem reverse (h : Route valid hit g w xs)
    (unit : ∀ i j, valid i j → alt j i)
    (touch : ∀ i j, hit i j → arc j i) :
    Route alt arc w g (flipped xs) := by
  induction h with
  | one v => exact .one (unit _ _ v)
  | step v e _ ih =>
    rw [flipped,List.reverse_cons,List.map_append]
    exact ih.append (touch _ _ e) (unit _ _ v)
end Route

namespace Deck
variable (h : Deck L key pair mate g t)
include h

theorem peel (ne : mate (pair g) ≠ t) :
    Deck ((L.erase g).erase (pair g)) key pair mate (mate (pair g)) t := by
  obtain ⟨p,nt,ng,inv,_⟩ := h.line g h.start h.apart
  obtain ⟨m,mg,mp,rev⟩ := h.edge _ p ng.symm
  have rem (x : Nat) : x ∈ (L.erase g).erase (pair g) ↔ x ≠ pair g ∧ x ≠ g ∧ x ∈ L :=
    (h.nd.erase g).mem_erase_iff.trans (and_congr_right (fun _ => h.nd.mem_erase_iff))
  refine ⟨(h.nd.erase g).erase _,(rem _).mpr ⟨mp.symm,mg,m⟩,
    (rem _).mpr ⟨nt.symm,h.apart.symm,h.finish⟩,ne,?_,?_,?_⟩
  · intro x mx xt
    obtain ⟨xp,xg,xl⟩ := (rem x).mp mx
    obtain ⟨q,a,b,c,d⟩ := h.line _ xl xt
    exact ⟨(rem _).mpr ⟨fun eq => xg (c.symm.trans ((congrArg pair eq).trans inv)),
      fun eq => xp (c.symm.trans (congrArg pair eq)),q⟩,a,b,c,d⟩
  · intro i mi it j mj jt
    exact h.only i ((rem _).mp mi).2.2 it j ((rem _).mp mj).2.2 jt
  intro x mx xm
  obtain ⟨xp,xg,xl⟩ := (rem x).mp mx
  obtain ⟨q,u,v,w⟩ := h.edge _ xl xg
  exact ⟨(rem _).mpr ⟨fun e => xm (w.symm.trans (congrArg mate e)),u,q⟩,
    fun e => xp (w.symm.trans ((congrArg mate e).trans rev)),v,w⟩

theorem walked (fuel : L.length ≤ 2*n+1) :
    let xs := walk pair mate t n g
    Route (Pass L pair t) (Next mate) g (mate t) xs ∧
      (keys key xs).Nodup ∧ xs.length ≤ n := by
  induction n generalizing g L with
  | zero =>
    have p := h.nd.mem_erase_iff.mpr ⟨h.apart.symm,h.finish⟩
    have l := List.length_pos_of_mem p
    rw [List.length_erase_of_mem h.start] at l
    omega
  | succ n ih =>
    obtain ⟨p,nt,ng,inv,_⟩ := h.line g h.start h.apart
    obtain ⟨m,mg,mp,rev⟩ := h.edge _ p ng.symm
    have head : Pass L pair t g (pair g) := ⟨h.start,h.apart,rfl⟩
    simp only [walk]
    by_cases eq : mate (pair g) = t
    · rw [ite_eq_left eq,←show pair g = mate t from rev.symm.trans (congrArg mate eq)]
      exact ⟨.one head,by simp [keys],by simp⟩
    rw [ite_eq_right eq]
    have pg := h.nd.mem_erase_iff.mpr ⟨ng.symm,p⟩
    have bound : ((L.erase g).erase (pair g)).length ≤ 2*n+1 := by
      rw [List.length_erase_of_mem pg,List.length_erase_of_mem h.start]
      omega
    obtain ⟨path,nd,len⟩ := ih (h.peel eq) bound
    have old : ∀ i j, Pass ((L.erase g).erase (pair g)) pair t i j → Pass L pair t i j :=
      fun i j u => ⟨List.mem_of_mem_erase (List.mem_of_mem_erase u.1),u.2⟩
    refine ⟨.step head rfl (path.narrow old (fun _ _ _ _ _ _ e => e)),
      List.nodup_cons.mpr ⟨?_,nd⟩,Nat.succ_le_succ len⟩
    intro mem
    obtain ⟨⟨i,j⟩,live,same⟩ := List.mem_map.mp mem
    obtain ⟨inside,it,_⟩ := path.member live
    obtain ⟨ip,prior⟩ := (h.nd.erase g).mem_erase_iff.mp inside
    obtain ⟨ig,li⟩ := h.nd.mem_erase_iff.mp prior
    exact (h.only g h.start h.apart i li it same).elim ig ip

#print axioms peel
#print axioms walked
end Deck
end BoardWalk
