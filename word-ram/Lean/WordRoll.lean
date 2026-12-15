import WordTreeBuild

/-! Descending laminar rollups. Each selected pair is grouped when its first containing
cut is visited, not once per containing cut. A completed subtotal is a single item
whose new representative is the tip. The List Nat field is ghost support, never
a data structure to concatenate in the word execution. -/
namespace WordRoll
open WordTree
set_option maxHeartbeats 1800000

abbrev Bin := Nat × List Nat
abbrev Pool := List Bin
abbrev Step := Nat × Pool
variable {S : Masks} {cs xs : List Nat} {tip : Nat→Nat} {j k : Nat} {pool : Pool}

def members (S : Masks) (k : Nat) (pool : Pool) := pool.filter fun b=>S k b.1
def rest (S : Masks) (k : Nat) (pool : Pool) := pool.filter fun b=> !S k b.1
def tags (pool : Pool) := pool.flatMap Prod.snd
def card (S : Masks) (k : Nat) (pool : Pool) := tags (members S k pool)
def collapse (S : Masks) (tip : Nat→Nat) (k : Nat) (pool : Pool) :=
  (tip k,card S k pool)::rest S k pool

theorem split (S : Masks) (k : Nat) (pool : Pool) :
    (members S k pool++rest S k pool).Perm pool := List.filter_append_perm _ _

theorem keep (mask : ∀x y,S k x=true→S k y=true→S j x=S j y)
    (inset : S k (tip k)=true) (pool : Pool) :
    (card S j (collapse S tip k pool)).Perm (card S j pool) := by
  have old := ((split S k pool).filter (fun b=>S j b.1)).map Prod.snd
  unfold card tags members
  rw [List.flatMap_def,List.flatMap_def]
  apply List.Perm.trans _ old.flatten
  rw [List.filter_append,List.map_append,List.flatten_append]
  have same (x : Bin) (m : x∈members S k pool) : S j x.1=S j (tip k) :=
    mask _ _ (List.mem_filter.mp m).2 inset
  cases e : S j (tip k) with
  | false =>
    have z : (members S k pool).filter (fun b=>S j b.1)=[] :=
      List.filter_eq_nil_iff.mpr fun x m=>by rw [same x m,e];decide
    rw [z];simp only [collapse,List.filter_cons,e,Bool.false_eq_true,ite_false,
      List.map_nil,List.flatten_nil,List.nil_append,List.Perm.refl]
  | true =>
    have z : (members S k pool).filter (fun b=>S j b.1)=members S k pool :=
      List.filter_eq_self.mpr fun x m=>(same x m).trans e
    rw [z];simp only [collapse,List.filter_cons,e,ite_true,List.map_cons,List.flatten_cons,
      card,tags,List.flatMap_def,List.Perm.refl]

structure Plan where
  left : Pool
  rows : List Step
  checks : Nat

def roll (S : Masks) (tip : Nat→Nat) (initial : Pool) : List Nat → Plan
  | [] => ⟨initial,[],0⟩
  | k::ks =>
    let p := roll S tip initial ks
    ⟨collapse S tip k p.left,p.rows++[(k,members S k p.left)],p.checks+p.left.length⟩

def joins (rows : List Step) := (rows.map (fun e=>e.2.length)).sum

theorem bill (S : Masks) (tip : Nat→Nat) (initial : Pool) (cs : List Nat) :
    let p := roll S tip initial cs
    joins p.rows+p.left.length = initial.length+cs.length ∧
    p.checks ≤ cs.length*(initial.length+cs.length) ∧ p.rows.map Prod.fst=cs.reverse := by
  induction cs with
  | nil => simp [roll,joins]
  | cons k ks ih =>
    let p:=roll S tip initial ks
    have eq := (split S k p.left).length_eq
    rw [List.length_append] at eq
    have cost : joins (p.rows++[(k,members S k p.left)])=joins p.rows+(members S k p.left).length := by
      simp [joins,List.sum_append]
    obtain ⟨f,g,m⟩ := ih
    change joins p.rows+p.left.length=initial.length+ks.length at f
    change p.checks≤_ at g
    change p.rows.map Prod.fst=ks.reverse at m
    simp only [roll,List.length_cons,collapse,List.map_append,List.map_cons,List.map_nil,List.reverse_cons]
    change joins (p.rows++[(k,members S k p.left)])+((rest S k p.left).length+1)= _ ∧
      p.checks+p.left.length≤_ ∧ p.rows.map Prod.fst++[k]=ks.reverse++[k]
    rw [cost,m]
    have z := Nat.mul_le_mul_left ks.length (show initial.length+ks.length≤initial.length+(ks.length+1) by omega)
    rw [Nat.succ_mul]
    exact ⟨by omega,by omega,rfl⟩

def Sound (S : Masks) (initial : Pool) (p : Plan) :=
  ∀e∈p.rows,(tags e.2).Perm (card S e.1 initial)

theorem correct (ord : Ordered S cs) (inside : ∀k∈cs,S k (tip k)=true) (initial : Pool) :
    let p:=roll S tip initial cs
    Sound S initial p ∧
    ∀ j,(∀ k∈cs,∀x y,S k x=true→S k y=true→S j x=S j y) →
      (card S j p.left).Perm (card S j initial) := by
  induction cs with
  | nil => simp [roll,Sound]
  | cons k ks ih =>
    obtain ⟨agree,docs⟩ := List.pairwise_cons.mp ord
    obtain ⟨sound,above⟩ := ih docs (fun l ml=>inside l (List.mem_cons_of_mem _ ml))
    constructor
    · intro e me
      rw [roll] at me
      rcases List.mem_append.mp me with a|a
      · exact sound _ a
      obtain rfl := List.mem_singleton.mp a
      exact above k agree
    intro j hj
    exact (keep (hj k List.mem_cons_self) (inside k List.mem_cons_self) _).trans
      (above j (fun l ml=>hj l (List.mem_cons_of_mem _ ml)))

def beginWith (ls : List Nat) : Pool := ls.map fun l=>(2*l,[l])

theorem projection (S : Masks) (k : Nat) (ls : List Nat) :
    card S k (beginWith ls) = ls.filter (fun l=>S k (2*l)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    unfold card tags members beginWith at *
    cases t : S k (2*l) <;> simp [t,ih]

#print axioms correct
#print axioms bill
end WordRoll
