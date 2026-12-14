import ParityStitch

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Recursive local height invariant. The stem of an old unit is its bud,
or one designated end of a singleton pair. Each child is traversed either
way. We require neither a list of old routes through the parent nor
injectivity of the exposed ports of the parent.
-/
namespace ParityNest
open ParityChain ParityRoute ParityStitch
variable {V L : Type} {ls : List L} {h : V → Int}

structure Outlet (ls : List L) (h : V → Int) (area : L → Prop)
    (d : V) (ports : V → Prop) where
  dig : V → L → Int
  free : ¬ ports d
  size : ∀ y, ports y → small (dig y)
  nonzero : ∀ y, ports y → ∃ i ∈ ls, dig y i ≠ 0
  support : ∀ y, ports y → ∀ i ∈ ls, dig y i ≠ 0 → area i
  sum : ∀ y, ports y → h d + h y = code (dig y) ls
  unique : ∀ y z, ports y → ports z → (∀ i ∈ ls, dig y i = dig z i) → y = z

variable {area : L → Prop} {d : V} {ports : V → Prop}

def leaf (e : V) (ne : e ≠ d) (f : L → Int) (hf : small f)
    (hn : ∃ i ∈ ls, f i ≠ 0) (ha : ∀ i ∈ ls, f i ≠ 0 → area i)
    (hs : h d + h e = code f ls) : Outlet ls h area d (fun y => y = e) where
  dig := fun _ => f
  free := Ne.symm ne
  size := fun _ _ => hf
  nonzero := fun _ _ => hn
  support := fun _ _ => ha
  sum := fun _ he => he.symm ▸ hs
  unique := fun _ _ he hz _ => he.trans hz.symm

def rebase (o : Outlet ls h area d ports) (h' : V → Int) (d' : V)
    (free : ¬ ports d') (eq : ∀ y, ports y → h' d' + h' y = h d + h y) :
    Outlet ls h' area d' ports where
  dig := o.dig
  free := free
  size := o.size
  nonzero := o.nonzero
  support := o.support
  sum := fun y hy => (eq y hy).trans (o.sum y hy)
  unique := o.unique

structure Child (ls : List L) (h : V → Int) where
  area : L → Prop
  stem : V
  ports : V → Prop
  old : Outlet ls h area stem ports
  chosen : V
  mem : ports chosen
  forward : Bool

variable (t : Child ls h)
def atLeft := if t.forward then t.stem else t.chosen
def atRight := if t.forward then t.chosen else t.stem
def boundary (y : V) := y = t.stem ∨ t.ports y

variable [DecidableEq V]
def side (y : V) := if y = t.stem then !t.forward else t.forward
def port (y : V) := if y = t.stem then t.chosen else y

theorem inside (y : V) (hy : boundary t y) : t.ports (port t y) := by
  unfold port
  split
  · exact t.mem
  · exact hy.resolve_left (by assumption)

theorem local_sum (y : V) (hy : boundary t y) :
    h y + h (if side t y then atLeft t else atRight t) =
      code (t.old.dig (port t y)) ls := by
  rw [← t.old.sum _ (inside t y hy)]
  by_cases he : y = t.stem <;> cases hf : t.forward <;>
    simp [side,port,atLeft,atRight,hf,he,Int.add_comm]

theorem local_unique (y z : V) (s : side t y = side t z) (p : port t y = port t z) :
    y = z := by
  by_cases hy : y = t.stem <;> by_cases hz : z = t.stem <;> cases hf : t.forward <;>
    simp [side,port,hf,hy,hz] at s p ⊢ <;> assumption

omit [DecidableEq V] in
theorem pair_sum : h (atLeft t) + h (atRight t) = code (t.old.dig t.chosen) ls := by
  rw [← t.old.sum t.chosen t.mem]
  cases hf : t.forward <;> simp [atLeft,atRight,hf,Int.add_comm]

structure Lineup (ls : List L) (h : V → Int) (E : V → Prop) where
  last : Nat
  sub : Nat → Child ls h
  owner : L → Nat
  valid : ∀ i ∈ ls, owner i ≤ last
  privateLine : ∀ j, j ≤ last → ∀ i ∈ ls, (sub j).area i → owner i = j
  idx : V → Nat
  located : ∀ y, E y → idx y ≤ last
  member : ∀ y, E y → boundary (sub (idx y)) y
  first : E (atLeft (sub 0)) ∧ idx (atLeft (sub 0)) = 0
  final : E (atRight (sub last)) ∧ idx (atRight (sub last)) = last
  tight : ∀ i, i < last → h (atRight (sub i)) + h (atLeft (sub (i+1))) = 0

variable {E : V → Prop} (u : Lineup ls h E)
def a := atLeft (u.sub 0)
def b := atRight (u.sub u.last)
def main (i : L) := (u.sub (u.owner i)).old.dig (u.sub (u.owner i)).chosen i
def tail (y : V) := (u.sub (u.idx y)).old.dig (port (u.sub (u.idx y)) y)

omit [DecidableEq V] in
theorem private_digit (j : Nat) (hj : j ≤ u.last) (y : V) (hy : (u.sub j).ports y)
    (i : L) (hi : i ∈ ls) (hn : (u.sub j).old.dig y i ≠ 0) : u.owner i = j :=
  u.privateLine j hj i hi ((u.sub j).old.support y hy i hi hn)

theorem member_port (y : V) (hy : E y) :
    (u.sub (u.idx y)).ports (port (u.sub (u.idx y)) y) :=
  inside _ y (u.member y hy)

theorem left_end : side t (atLeft t) = false := by
  have hn : t.chosen ≠ t.stem := fun e => t.old.free (e ▸ t.mem)
  cases hf : t.forward <;> simp [side,atLeft,hf,hn]

theorem right_end : side t (atRight t) = true := by
  have hn : t.chosen ≠ t.stem := fun e => t.old.free (e ▸ t.mem)
  cases hf : t.forward <;> simp [side,atRight,hf,hn]

def chain : Chain E (a u) (b u) L where
  last := u.last
  locked := by
    intro one
    have idx : ∀ y, E y → u.idx y = 0 := fun y hy =>
      Nat.eq_zero_of_le_zero (Nat.le_trans (u.located y hy) (Nat.le_of_eq one))
    cases hf : (u.sub 0).forward
    · right
      intro y hy hs
      rw [idx y hy] at hs
      by_cases he : y = (u.sub 0).stem
      · simp [b,atRight,one,hf,he]
      · simp [side,hf,he] at hs
    · left
      intro y hy hs
      rw [idx y hy] at hs
      by_cases he : y = (u.sub 0).stem
      · simp [a,atLeft,hf,he]
      · simp [side,hf,he] at hs
  ls := ls
  owner := u.owner
  idx := u.idx
  left := fun y => side (u.sub (u.idx y)) y
  core := main u
  part := tail u
  size := fun i => (u.sub (u.owner i)).old.size _ (u.sub (u.owner i)).mem i
  localSize := fun y hy => (u.sub (u.idx y)).old.size _ (member_port u y hy)
  location := u.valid
  used := by
    intro j hj
    obtain ⟨i,hi,hn⟩ := (u.sub j).old.nonzero _ (u.sub j).mem
    have ho := private_digit u j hj _ (u.sub j).mem i hi hn
    exact ⟨i,hi,ho,by unfold main; rw [ho]; exact hn⟩
  terminal := by
    intro y hy
    obtain ⟨i,hi,hn⟩ := (u.sub (u.idx y)).old.nonzero _ (member_port u y hy)
    exact ⟨i,hi,private_digit u _ (u.located y hy) _ (member_port u y hy) i hi hn,hn⟩
  child := by
    intro y z hy hz e s p
    have py := member_port u y hy
    have pz := member_port u z hz
    unfold tail at p
    rw [← e] at s p pz
    apply local_unique _ y z s
    apply (u.sub (u.idx y)).old.unique _ _ py pz
    intro i hi
    by_cases ho : u.owner i = u.idx y
    · exact p i hi ho
    · have zero := fun v hv => Classical.byContradiction
        (fun hn => ho (private_digit u _ (u.located y hy) v hv i hi hn))
      exact (zero _ py).trans (zero _ pz).symm
  valid := u.located
  first := ⟨u.first.1,u.first.2,by unfold a; rw [u.first.2]; exact left_end _⟩
  final := ⟨u.final.1,u.final.2,by unfold b; rw [u.final.2]; exact right_end _⟩

theorem code_eq {f g : L → Int} (e : ∀ i ∈ ls, f i = g i) : code f ls = code g ls := by
  induction ls with
  | nil => rfl
  | cons i is ih =>
    rw [code,code,e i List.mem_cons_self,ih (fun j hj => e j (by simp [hj]))]

def track : Track (chain u) h (-h (a u)) (-h (b u)) where
  l := fun i => atLeft (u.sub i)
  r := fun i => atRight (u.sub i)
  start := rfl
  stop := rfl
  head := by omega
  tail := by omega
  join := u.tight
  pass := by
    intro j hj
    rw [pair_sum]
    apply code_eq
    intro i hi
    change _ = if u.owner i = j then main u i else 0
    by_cases he : u.owner i = j
    · rw [if_pos he]; unfold main; rw [he]
    · rw [if_neg he]
      exact Classical.byContradiction (fun hn =>
        he (private_digit u j hj _ (u.sub j).mem i hi hn))
  pair := by
    intro y hy
    change h y + h (if side (u.sub (u.idx y)) y then atLeft (u.sub (u.idx y))
      else atRight (u.sub (u.idx y))) = _
    rw [local_sum _ y (u.member y hy)]
    apply code_eq
    intro i hi
    change _ = if u.owner i = u.idx y then tail u y i else 0
    split
    · rfl
    · exact Classical.byContradiction (fun hn =>
        (by assumption : u.owner i ≠ u.idx y)
          (private_digit u _ (u.located y hy) _ (member_port u y hy) i hi hn))

def union (i : L) := (u.sub (u.owner i)).area i

def segments (equal : h (a u) = h (b u)) : Segments (chain u) h (-h (a u)) := by
  have s := track u
  rw [← equal] at s
  exact s

theorem occupied (y : V) (hy : E y) : ∃ i ∈ ls, digitsAt (chain u) y i ≠ 0 := by
    obtain ⟨i,hi,ho,hn⟩ := (chain u).terminal y hy
    exact ⟨i,hi,by simp [digitsAt,ho,hn]⟩

theorem contained (y : V) (hy : E y) (i : L) (hi : i ∈ ls)
    (hn : digitsAt (chain u) y i ≠ 0) : union u i := by
    change (u.sub (u.owner i)).area i
    change (if u.owner i = u.idx y then tail u y i else
      if (if side (u.sub (u.idx y)) y then u.owner i < u.idx y else u.idx y < u.owner i)
      then main u i else 0) ≠ 0 at hn
    split at hn
    · rename_i e
      rw [e]
      exact (u.sub (u.idx y)).old.support _ (member_port u y hy) i hi hn
    · have non : main u i ≠ 0 := by intro e; simp [e] at hn
      exact (u.sub (u.owner i)).old.support _ (u.sub (u.owner i)).mem i hi non

def merge (tie : h (a u) = h (b u)) (g : V) (pick : g = a u ∨ g = b u) (h' : V → Int) (d' : V)
    (fresh : ¬ E d') (bud : h' d' = h (a u)) (stay : ∀ y, E y → y ≠ g → h' y = h y) :
    Outlet ls h' (union u) d' (fun y => E y ∧ y ≠ g) where
  dig := digitsAt (chain u)
  free := fun e => fresh e.1
  size := fun _ hy => small_at _ hy.1
  nonzero := fun y hy => occupied u y hy.1
  support := fun y hy => contained u y hy.1
  sum := by
    intro y hy
    have w := height (chain u) (assemble _ (segments u tie)) hy.1
    change h y = -h (a u) + code (digitsAt (chain u) y) ls at w
    rw [bud,stay y hy.1 hy.2]; omega
  unique := by
    intro y z hy hz e
    have p := assemble _ (segments u tie)
    have sy := height (chain u) p hy.1
    have sz := height (chain u) p hz.1
    have eq := code_eq e
    change code (digitsAt (chain u) y) (chain u).ls = code (digitsAt (chain u) z) (chain u).ls at eq
    exact distinct (chain u) p hy.1 hz.1 (by omega) tie pick hy.2 hz.2

#print axioms inside
#print axioms local_sum
#print axioms local_unique
#print axioms pair_sum
#print axioms private_digit
#print axioms member_port
#print axioms left_end
#print axioms right_end
#print axioms code_eq
#print axioms occupied
#print axioms contained
end ParityNest
