import PortSearchGoal

/-!
At the first search every active row is the unique sending endpoint of
its launch pair. Every other incident endpoint belongs to an undiscovered
ordinary pair. The first event is therefore a minimum over the full panel,
with no factor two and no blossom term. A zero mask is tested over the
field; the price difference itself uses the independent Lex bank.
-/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex tag)
open ParityPriceDigits (count)

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {i j : Nat}

/-- Cells preserved throughout the first scan, relative to its input. -/
structure Same (x y : Ctrl F P) : Prop where
  idx : ∀ k ≤ 6, y.index k = x.index k
  val : ∀ k, k ≤ 6 ∨ 16 ≤ k → y.value k = x.value k
  field : y.field = x.field
  res : y.result = x.result

theorem Same.refl (x : Ctrl F P) : Same x x :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩

theorem Same.trans (h : Same x y) (k : Same y z) : Same x z :=
  ⟨fun i hi => (k.idx i hi).trans (h.idx i hi),
   fun i hi => (k.val i hi).trans (h.val i hi),k.field.trans h.field,k.res.trans h.res⟩

def pairPrice (x : Ctrl F P) (j : Nat) : Lex P :=
  ⟨x.value (slot j),x.value (slot j+1)⟩

def best (x : Ctrl F P) : Lex P := ⟨x.value 9,x.value 10⟩

theorem Same.price (h : Same x y) (j : Nat) : pairPrice y j = pairPrice x j := by
  rw [pairPrice,pairPrice,h.val _ (by unfold slot; omega),h.val _ (by unfold slot; omega)]

theorem Same.endpoints (h : Same x y) : stored y = stored x :=
  funext fun j => h.price (j/2)

variable [Field F] [IntModule P] [LE P]

def gap (u : Input F P) (x : Ctrl F P) (i j : Nat) :=
  pairPrice x j - pairPrice x (count u + i)

def hit (u : Input F P) (x : Ctrl F P) (i j : Nat) :=
  x.field (loc u i (2*j)) ≠ 0 ∨ x.field (loc u i (2*j+1)) ≠ 0

def cell (u : Input F P) (x : Ctrl F P) (i j : Nat) :=
  i < u.m ∧ j < count u ∧ hit u x i j

/-- The current best is always attained, possibly by the seed whose
    coordinate is beyond the scan cursor. -/
structure Least (u : Input F P) (x : Ctrl F P) (i j : Nat) (d : Lex P) : Prop where
  witness : ∃ a b, cell u x a b ∧ d = gap u x a b
  lower : ∀ a b, cell u x a b → a < i ∨ a = i ∧ b < j → d ≤ gap u x a b

variable {d e : Lex P}

theorem Least.step [Std.IsLinearOrder P] (h : Least u x i j d) (hi : i < u.m) (hj : j < count u)
    (rule : (hit u x i j ∧ e = gap u x i j ∧ e ≤ d) ∨
      (e = d ∧ (hit u x i j → d ≤ gap u x i j))) :
    Least u x i (j+1) e := by
  rcases rule with ⟨f,rfl,sm⟩ | ⟨rfl,le⟩
  · refine ⟨⟨i,j,⟨hi,hj,f⟩,rfl⟩,?_⟩
    intro a b c prior
    by_cases eq : a=i ∧ b=j
    · obtain ⟨rfl,rfl⟩ := eq
      exact Std.le_refl _
    · exact Std.IsPreorder.le_trans _ _ _ sm (h.lower a b c (by omega))
  · refine ⟨h.witness,?_⟩
    intro a b c prior
    by_cases eq : a=i ∧ b=j
    · obtain ⟨rfl,rfl⟩ := eq
      exact le c.2.2
    · exact h.lower a b c (by omega)

theorem Least.nextRow (h : Least u x i (count u) d) : Least u x (i+1) 0 d := by
  refine ⟨h.witness,?_⟩
  intro a b c prior
  have := c.2.1
  exact h.lower a b c (by omega)

variable [DecidableLE P] {sc : Scalars P}

theorem seed (h : Begin sc u x) (pos : 0 < u.m) (even : u.m % 2 = 0) :
    Least u x 0 0 (gap u x 0 u.g) := by
  refine ⟨⟨0,u.g,⟨pos,?_,.inl ?_⟩,rfl⟩,?_⟩
  · unfold count
    omega
  · have filled : Fill u x.field u.m 0 := h.mem.data
    rw [show 2*u.g = u.n by rfl,filled.done pos (by unfold span; omega)]
    rw [matrix,ite_eq_left pos,ite_eq_right (by omega),ite_eq_left (by omega)]
    exact Ne.symm Field.zero_ne_one
  · intro a b _ h
    omega

theorem Same.restore (h : Same x y) (start : Begin sc u x) :
    Begin sc u {y with pc := 87} := by
  refine ⟨rfl,start.mem.keep (h.idx 0 (by decide)) (h.idx 1 (by decide)) (h.idx 2 (by decide))
    (h.idx 4 (by decide)) (h.idx 6 (by decide)) (fun i hi => h.val i (.inl hi)) h.field h.res,
    ?_,?_⟩
  · intro i hi
    change y.value (slot i) = _ ∧ y.value (slot i+1) = _
    rw [h.val _ (by unfold slot; omega),h.val _ (by unfold slot; omega)]
    exact start.prices i hi
  · have t : table u y = table u x := by simp only [table,h.field]
    change ParityInit.Valid _ _ _ (stored y) (table u y)
    rw [h.endpoints,t]
    exact start.ready

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem bounds (even : u.m%2=0) : 2 * count u = u.n + u.m := by
  unfold Input.n count
  omega

omit [Field F] [IntModule P] [LE P] [DecidableLE P] in
theorem ordinaryName (even : u.m%2=0) (hj : j < count u) (b : Nat) (hb : b ≤ 1) :
    2*j+b ∈ nonbasis u := by
  rw [nonbasis,ordinaryLabels _ even]
  have := bounds even
  exact List.mem_append_left _ (List.mem_range.mpr (by omega))

theorem tableAt (_h : Begin sc u x) (even : u.m%2=0) (hi : i < u.m)
    (hj : j < count u) (b : Nat) (hb : b ≤ 1) :
    (table u x).M (root u i) (2*j+b) = x.field (loc u i (2*j+b)) := by
  have row : root u i ∈ roots u := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  change ParityPeelMixed.pad _ _ _ _ _ = _
  rw [ParityPeelMixed.pad,ite_eq_left ⟨row,ordinaryName even hj b hb⟩,reindex,
    show (root u i-(u.n+u.m))/2 = i by unfold root;omega]

theorem panel (h : Begin sc u x) (even : u.m%2=0) {r s : Nat}
    (nz : (table u x).M r s ≠ 0) :
    ∃ a b, cell u x a b ∧ stored x s - stored x r = gap u x a b := by
  obtain ⟨row,col⟩ := h.ready.panel _ _ nz
  change r ∈ roots u at row
  change s ∈ nonbasis u at col
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp row
  have hi := List.mem_range.mp ha
  have rr : root u a ∈ roots u := List.mem_map.mpr ⟨_,ha,rfl⟩
  have eq : (table u x).M (root u a) s = x.field (loc u a s) := by
    change ParityPeelMixed.pad _ _ _ _ _ = _
    rw [ParityPeelMixed.pad,ite_eq_left ⟨rr,col⟩,reindex,
       show (root u a-(u.n+u.m))/2=a by unfold root;omega]
  rw [eq] at nz
  have low : s < u.n+u.m := by
    apply Classical.byContradiction
    intro ge
    apply nz
    have fill : Fill u x.field u.m 0 := h.mem.data
    rw [fill.done hi (names u even s col).1,matrix,ite_eq_left hi,ite_eq_right (by omega),ite_eq_right (by omega)]
  have := bounds even
  refine ⟨a,s/2,⟨hi,by omega,?_⟩,?_⟩
  · unfold hit
    by_cases e : s=2*(s/2)
    · left; rwa [← e]
    · right; rwa [show 2*(s/2)+1=s by omega]
  · change pairPrice x (s/2) - pairPrice x (root u a/2) = _
    rw [launchIndex u even,show 2*(count u+a)/2=count u+a by omega]
    rfl

theorem hitPanel (h : Begin sc u x) (even : u.m%2=0)
    (c : cell u x i j) :
    ∃ r s, (table u x).M r s ≠ 0 ∧ gap u x i j = stored x s - stored x r := by
  have side (b : Nat) (hb : b ≤ 1) :
      gap u x i j = stored x (2*j+b) - stored x (root u i) := by
    change _ = pairPrice x ((2*j+b)/2) - pairPrice x (root u i/2)
    rw [show (2*j+b)/2=j by omega,launchIndex u even,
        show 2*(count u+i)/2=count u+i by omega]
    rfl
  rcases c with ⟨hi,hj,hz|hz⟩
  · exact ⟨_,_,by rw [tableAt h even hi hj 0 (by decide)]; exact hz,side 0 (by decide)⟩
  · exact ⟨_,_,by rw [tableAt h even hi hj 1 (by decide)]; exact hz,side 1 (by decide)⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem positive (h : Begin sc u x) (even : u.m%2=0) (hi : i < u.m) (hj : j < count u) :
    0 < gap u x i j := by
  have ord : pair j ∈ ordinary u := by
    change pair j ∈ ParityCollision.lines u
    rw [ParityPriceDigits.listed]
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr hj,rfl⟩
  have rootp : pair (count u+i) ∈ units u :=
    memberLaunch u even (by omega) (by unfold grand;omega)
  have js : j < grand u := by unfold grand; omega
  have is' : count u+i < grand u := by unfold grand; omega
  have l := lower u sc even rootp ord
  rw [← quote_eq sc u even js,← quote_eq sc u even is'] at l
  have h₁ := sc.halves (quote sc u j)
  have h₂ := sc.halves (quote sc u (count u+i))
  have strict : 0 < (gap u x i j).main := by
    change 0 < x.value (slot j) - x.value (slot (count u+i))
    rw [(h.prices j js).1,(h.prices _ is').1]
    grind
  change (0 : Lex P) ≤ gap u x i j ∧ ¬ gap u x i j ≤ 0
  rw [ParityPrice.compare,ParityPrice.compare]
  have gz : (0:Lex P).main = 0 := rfl
  rw [gz]
  grind

def First (u : Input F P) (x : Ctrl F P) (d : Lex P) : Prop :=
  0 < d ∧ (∃ r s, (table u x).M r s ≠ 0 ∧ d = stored x s - stored x r) ∧
  ∀ r s, (table u x).M r s ≠ 0 → d ≤ stored x s - stored x r

theorem event (h : Begin sc u x) (even : u.m%2=0) (l : Least u x u.m 0 d) : First u x d := by
  obtain ⟨a,b,c,eq⟩ := l.witness
  refine ⟨eq.symm ▸ positive h even c.1 c.2.1,?_,?_⟩
  · rw [eq]
    exact hitPanel h even c
  · intro r s nz
    obtain ⟨a,b,c,hh⟩ := panel h even nz
    rw [hh]
    exact l.lower _ _ c (.inl c.1)

#print axioms seed
#print axioms positive
#print axioms event
end PortEvent

