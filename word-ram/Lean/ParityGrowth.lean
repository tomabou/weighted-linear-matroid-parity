import ParityDecode

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Build the sender data, rather than assuming it, for the part of a
search in which every unit is a single real line. All the padded lines
are included, as are both orientations of each discovered line.
-/
namespace ParityGrowth
open ParityCode ParityPad ParityCollision ParityGuard ParityUnits ParityBR
  ParityDefect ParitySenderTrack ParitySenderPair ParitySenderCuts ParitySenderReal
  ParityRoute

variable {F P Q : Type} (u : Input F P) (B : List Nat) (h : Nat → Q)
  (G : Graph Nat)

def ids := List.range (u.g+u.m/2)
theorem padded : lines u = (ids u).map ParityCode.pair := by
  rw [lines,Input.G,extra,ids,List.range_eq_range',List.range_eq_range',←List.map_append]
  congr 1
  simpa using (List.range'_append_1 (s:=0) (m:=u.g) (n:=u.m/2))

theorem live_iff (x : Nat) : x ∈ ParityBud.ends (lines u) ↔ x/2 ∈ ids u := by
  rw [padded,ids,List.range_eq_range',ParityPad.labels]
  simp only [List.mem_range',Nat.zero_add,Nat.mul_zero,Nat.one_mul]
  constructor
  · rintro ⟨i,hi,hi'⟩; exact ⟨x/2,by omega,rfl⟩
  · rintro ⟨i,hi,hi'⟩; exact ⟨x,by omega,rfl⟩

structure State where
  parent : Nat → Option Nat
  gate : Nat → Nat
  depth : Nat → Nat

def start : State := ⟨fun _ => none, fun _ => 0, fun _ => 0⟩

def source (k : Nat) := single B (pair k)
def frame (s : State) : Frame Nat Nat Q where
  block x := x/2
  pos x := decide (x ∈ B)
  h := h
  role x := if x/2 ∈ ids u then
      if source B (x/2) then .plus
      else if s.parent (x/2) = none then .idle
      else if x = s.gate (x/2) then .minus else .plus
    else .idle

variable (s : State)

structure Law : Prop where
  ok : ∀ k r, s.parent k = some r →
    k ∈ ids u ∧ source B k = false ∧ s.gate k / 2 = k ∧
    G.edge r (s.gate k) ∧ (frame u B h s).role r = .plus ∧ s.depth (r/2) < s.depth k

theorem initial : Law u B h G start := ⟨by simp [start]⟩

theorem plus (x : Nat) : (frame u B h s).role x = .plus ↔
    x/2 ∈ ids u ∧ (source B (x/2) = true ∨
      (s.parent (x/2) ≠ none ∧ x ≠ s.gate (x/2))) := by
  simp only [frame]
  grind

theorem live (x : Nat) (sx : (frame u B h s).role x = .plus) :
    x ∈ ParityBud.ends (lines u) := (live_iff u x).mpr ((plus u B h s x).mp sx).1

/-- One permanently blank digit permits a half-integral first event. -/
def ledger (u : Input F P) := (u.g+u.m/2)::ids u

def digit (k : Nat) (v : Int) (i : Nat) := if i = k then v else 0
def sign (x : Nat) : Int := if x ∈ B then -1 else 1

/-- `value` reads the doubled perturbation after a common translation.
    There is no assumed injectivity, collision restriction or path data. -/
structure Chart where
  value : Q → Int
  shift : Int
  confined : ∀ d, G.pos d → ∃ k, source B k = true ∧ ∀ i, d i → i/2 = k
  rev : ∀ i j, G.edge i j → G.edge j i
  paired : ∀ i j, i/2 ≠ j/2 → G.edge i j → value (h i) + value (h j) = shift
  src : ∀ x, x/2 ∈ ids u → source B (x/2) = true →
    value (h x) = code (digit (x/2) (sign B x)) (ledger u)
  norm : ∀ k ∈ ids u, source B k = false →
    value (h (2*k)) + value (h (2*k+1)) - shift =
      code (digit k (2*sign B (2*k))) (ledger u)

variable {u B h G s}
  (c : Chart u B h G) (a : Law u B h G s)
  {k x r : Nat}

theorem other {y : Nat} (hx : x/2 = k) (hy : y/2 = k) (ne : x ≠ y) :
    (x = 2*k ∧ y = 2*k+1) ∨ (y = 2*k ∧ x = 2*k+1) := by omega

theorem sourceNe {y : Nat} (hx : x/2 = k) (hy : y/2 = k)
    (src : source B k = true) (same : sign B x = sign B y) : x = y := by
  by_cases e : x = y
  · exact e
  rcases other hx hy e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [source,ParityDefect.single,ParityCode.pair,sign] at src same <;>
    by_cases a : 2*k ∈ B <;> by_cases b : 2*k+1 ∈ B <;> simp_all

def srcPiece (k : Nat) (hk : k ∈ ids u) (src : source B k = true) :
    Piece Nat (ledger u) where
  h x := if x / 2 = k then c.value (h x) else 0
  area i := i = k
  stem := 2*k+2
  ports x := x/2 = k
  gate := 2*k+2
  forward := true
  proof := {
    dig := fun x => digit k (sign B x)
    free := by omega
    size := by intro x _ i; simp only [digit,sign]; grind
    nonzero := by intro x _; refine ⟨k,List.mem_cons_of_mem _ hk,?_⟩; simp [digit,sign]; split <;> decide
    support := by intro x _ i _ nz; exact Classical.byContradiction (fun ne => nz (if_neg ne))
    sum := by
      intro x hx
      change x/2 = k at hx
      have z := c.src x (hx.symm ▸ hk) (hx.symm ▸ src)
      rw [hx] at z
      simp [hx,z]
    unique := by
      intro x y hx hy eq
      exact sourceNe hx hy src (by simpa [digit] using eq k (List.mem_cons_of_mem _ hk))
  }

def normPiece (k : Nat) (y : Nat) (hk : k ∈ ids u) (hy : y / 2 = k)
    (hn : source B k = false) : Piece Nat (ledger u) where
  h x := if x = y then c.value (h x) - c.shift else c.value (h x)
  area i := i = k
  stem := y
  ports x := x/2 = k ∧ x ≠ y
  gate := y
  forward := true
  proof := {
    dig := fun _ => digit k (2*sign B (2*k))
    free := by simp
    size := by intro x _ i; simp only [digit,sign]; grind
    nonzero := by intro x _; refine ⟨k,List.mem_cons_of_mem _ hk,?_⟩; simp [digit,sign]; split <;> decide
    support := by intro x _ i _ nz; exact Classical.byContradiction (fun ne => nz (if_neg ne))
    sum := by
      intro x hx
      have z := c.norm k hk hn
      simp only [if_true,if_neg hx.2]
      rcases other hx.1 hy hx.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    unique := by
      intro x z hx hz _
      obtain ⟨e1,e2⟩ := hx
      obtain ⟨e3,e4⟩ := hz
      omega
  }

def parts (c : Chart u B h G) (s : State) (k : Nat) : Option (Piece Nat (ledger u)) :=
  if hk : k ∈ ids u then
    if hs : source B k then some (srcPiece c k hk hs)
    else if hy : s.gate k / 2 = k then
      some (normPiece c k (s.gate k) hk hy (by simp_all))
    else none
  else none

def units (c : Chart u B h G) (a : Law u B h G s) : Units (frame u B h s) Nat where
  ls := ledger u
  owner := id
  depth := s.depth
  value := c.value
  prev := s.parent
  unit := parts c s
  privateLine := by
    intro k p ep i _ ei
    unfold parts at ep
    split at ep
    case isFalse => contradiction
    split at ep
    · cases ep; exact ei
    · split at ep
      · cases ep; exact ei
      · contradiction
  origin := 0
  parent := fun _ _ _ e => (a.ok _ _ e).2.2.2.2
  ready := by
    intro x sx
    obtain ⟨hk,hx⟩ := (plus u B h s x).mp sx
    simp only [frame] at *
    rw [parts,dif_pos hk]
    by_cases hs : source B (x/2) = true
    · rw [dif_pos hs]
      have no : s.parent (x/2) = none := by
        cases e : s.parent (x/2) with
        | none => rfl
        | some v => exact False.elim (by have := (a.ok _ _ e).2.1; grind)
      simp [srcPiece,Sends,enter,no,base]
    · obtain ⟨he,ne⟩ := hx.resolve_left hs
      obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp he
      obtain ⟨_,_,hy,edge,_,lt⟩ := a.ok _ _ hr
      rw [dif_neg hs,dif_pos hy]
      have z := c.paired _ _ (by rw [hy]; intro e; rw [e] at lt; omega) edge
      simp [normPiece,Sends,enter,ne,base,hr]
      omega


include a in
theorem inlet (er : s.parent k = some r) (p : Piece Nat (ledger u)) (e : parts c s k = some p) :
    s.gate k = enter p ∧ ParitySender.receives (units c a) p (s.gate k) ∧
      p.h (s.gate k) = c.value (h (s.gate k)) - c.shift := by
  obtain ⟨hk,hs,hy,_⟩ := a.ok k r er
  rw [parts,dif_pos hk,dif_neg (by rw [hs]; decide),dif_pos hy] at e
  cases e
  simp [normPiece,enter,ParitySender.receives]

def atlas (c : Chart u B h G) (a : Law u B h G s) : Atlas (units c a) G where
  J x := [x]
  I x := [s.gate (x/2)]
  gate x := s.gate (x/2)
  rev := c.rev
  shift := c.shift
  tight := fun _ _ b e => c.paired _ _ b.1 e
  output := by
    intro v sv
    refine ⟨List.mem_cons_self,?_⟩
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨rfl,fun _ _ _ => sv⟩
  input := by
    intro v r sv er
    obtain ⟨_,hs,hy,edge,_⟩ := a.ok (v/2) r er
    refine ⟨List.mem_cons_self,edge,?_⟩
    intro j hj
    obtain rfl := List.mem_singleton.mp hj
    have ne := (((plus u B h s v).mp sv).2.resolve_left (by rw [hs]; decide)).2
    refine ⟨hy,fun e => ne (List.mem_singleton.mp e).symm,?_⟩
    intro i _ ne' e p hp
    obtain ⟨_,recv,val⟩ := inlet c a (k:=v/2) (r:=r) er p hp
    refine ⟨recv,?_⟩
    rw [val]
    change c.value (h _) - c.shift + c.value (h i) = 0
    have := c.paired _ _ ne' e
    omega
  listed := fun v r _ er p hp => (inlet c a (k:=v/2) (r:=r) er p hp).1

theorem onePort (W : List Nat) (x : Nat) (hx : x ∈ W)
    (iso : ∀ d, G.pos d → d x → ∀ i ∈ W, d i → i = x) : Port G W [x] x := by
  have b := ParityBRUnique.singleton G W x (fun _ => True) hx iso
  exact ⟨by simp,rfl,b.br4,b.isolated,b.odd⟩

theorem localPorts : Local (atlas c a) := by
  constructor
  · intro d p i j hi hj
    obtain ⟨_,_,e⟩ := c.confined d p
    exact (e _ hi).trans (e _ hj).symm
  · intro v _
    exact onePort [v] v List.mem_cons_self (fun _ _ _ _ hi _ => List.mem_singleton.mp hi)
  · intro w v _ ev
    refine ⟨onePort [s.gate (w/2),w] (s.gate (w/2)) List.mem_cons_self ?_,Or.inl (fun _ _ h₁ h₂ =>
      (List.mem_singleton.mp h₁).trans (List.mem_singleton.mp h₂).symm)⟩
    intro d pd dg
    obtain ⟨k,hk,e⟩ := c.confined d pd
    obtain ⟨_,sn,hy,_⟩ := a.ok (w/2) v ev
    rw [← e _ dg,hy,sn] at hk
    contradiction

theorem oddOne (t : Nat → Bool) (x : Nat) : Odd t [x] := by
  simp only [Odd,ParityBud.pop]
  cases t x <;> decide

theorem marks : Marks (atlas c a) :=
  ⟨fun t _ x _ => oddOne t x,fun t _ w _ _ _ => oddOne t (s.gate (w/2))⟩

theorem singletonLine (x i : Nat) :
    ParityDefect.single [x] (ParityCode.pair i) = true ↔ i = x/2 := by
  simp only [ParityDefect.single,ParityCode.pair,List.mem_singleton]
  by_cases l : 2*i = x <;> by_cases r : 2*i+1 = x <;> simp [l,r] <;> omega

theorem real : Real (atlas c a) B (lines u) := by
  refine ⟨nd_lines (nd u),?_,?_,?_⟩
  · intro e he
    rw [padded] at he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    change 2*i/2 = (2*i+1)/2
    omega
  · intro v sv root
    obtain ⟨hk,hx⟩ := (plus u B h s v).mp sv
    have src := hx.resolve_right (fun h => h.1 root)
    refine ⟨ParityCode.pair (v/2),by rw [padded]; exact List.mem_map_of_mem hk,src,?_⟩
    intro f hf
    rw [padded] at hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    change ParityDefect.single [v] (ParityCode.pair i) = true ↔ _
    rw [singletonLine]
    simp [ParityCode.pair]
    omega
  · intro w v sw ev e he
    rw [padded] at he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,hs,hy,_⟩ := a.ok (w/2) v ev
    have ne := (((plus u B h s w).mp sw).2.resolve_left (by rw [hs]; decide)).2
    change 2*i ∈ [s.gate (w/2), w] ↔ 2*i+1 ∈ [s.gate (w/2), w]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

theorem arm_in {v : Nat} {xs : List Nat} (way : Way (units c a) v xs x) :
    arm (atlas c a) v xs ⊆ ParityBud.ends (lines u) := by
  induction way with
  | last sx =>
    intro i hi
    have e := List.mem_singleton.mp (show i ∈ [_] from hi)
    subst i
    exact live u B h s _ sx
  | @next v w ws x sw er _ ih =>
    intro i hi
    rw [arm,tail_step] at hi
    rcases List.mem_append.mp hi with left|rest
    · have e : i = v := List.mem_singleton.mp left
      subst i
      exact live u B h s v (a.ok (w/2) v er).2.2.2.2.1
    rcases List.mem_append.mp rest with gate|later
    · have e : i = s.gate (w/2) := List.mem_singleton.mp gate
      rw [live_iff,e,(a.ok (w/2) v er).2.2.1]
      exact (a.ok (w/2) v er).1
    exact ih later

theorem path_in {x y : Nat} (sx : (frame u B h s).role x = .plus)
    (sy : (frame u B h s).role y = .plus) :
    path (atlas c a) x y ⊆ ParityBud.ends (lines u) :=
  List.append_subset.mpr ⟨(arm_in c a (generated (units c a) sx).2),
    (arm_in c a (generated (units c a) sy).2)⟩

#print axioms padded
#print axioms live_iff
#print axioms initial
#print axioms plus
#print axioms live
#print axioms other
#print axioms sourceNe
#print axioms inlet
#print axioms onePort
#print axioms localPorts
#print axioms oddOne
#print axioms marks
#print axioms singletonLine
#print axioms real
#print axioms arm_in
#print axioms path_in
end ParityGrowth
