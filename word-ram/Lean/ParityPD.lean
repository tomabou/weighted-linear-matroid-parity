import ParityEntrance
import ParityF3

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Local path decomposition under a normal two-entry blossom. Vertices are
logical names. The sets of allowed I and J routes describe the routing
dictionary (singletons, positive routes for I, any route for J). No BR
matching assertion is made by allowing a member in this dictionary.
-/
namespace ParityPD
open Lean.Grind ParityBud ParityEntrance

variable {V : Type}

structure Frame (V : Type) where
  edge : V → V → Prop
  label : V → Prop
  rank : V → Nat
  input : List V → Prop
  output : List V → Prop
  pair : V → V → Prop
  before : List V → V → Prop

/-- The six fields exhibit the four ends of the two adjacent nonempty
lists and the two actual subsequences, in path order. -/
structure Part (V : Type) where
  y : V
  i : List V
  last : V
  first : V
  j : List V
  x : V

def cells (p : Part V) := p.i ++ p.j

structure Link (G : Frame V) (s : V) (p : Part V) : Prop where
  fromLabel : G.label s
  toLabel : G.label p.x
  order : G.rank s < G.rank p.x
  iy : p.i.head? = some p.y
  il : p.i.getLast? = some p.last
  jf : p.j.head? = some p.first
  jx : p.j.getLast? = some p.x
  pd0i : G.input p.i
  pd0j : G.output p.j
  pd1 : G.edge s p.y
  pd2 : G.pair p.last p.first
  pd3 : ∀ z, G.label z → G.rank z < G.rank s → ∀ w ∈ cells p, ¬G.edge z w
  pd4j : ∀ w ∈ p.j, ¬G.edge s w
  pd4i : ∀ w ∈ p.i, G.before p.i w → ¬G.edge s w

inductive Tail (G : Frame V) : V → List V → V → Prop where
  | stop (s) : Tail G s [] s
  | next {s p rest t} (e : Link G s p) (h : Tail G p.x rest t) :
      Tail G s (cells p ++ rest) t

inductive Vertex (V : Type) where
  | old (x : V)
  | bud
  | tip

open Vertex

def liftP (p : Part V) : Part (Vertex V) :=
  ⟨old p.y,p.i.map old,old p.last,old p.first,p.j.map old,old p.x⟩

/-- Data before the creation of a normal blossom. New labels are old
vertices in H, following all existing labels in a given order. -/
structure Merge (G : Frame V) where
  r : V
  H : V → Prop
  outside : ¬H r
  rl : G.label r
  cap : Nat
  bound : ∀ z, G.label z → G.rank z < cap
  inj : ∀ z, G.label z → G.rank z = G.rank r → z = r
  routes : V → List V
  fresh : V → Prop
  late : V → Nat
  newOnly : ∀ z, fresh z → ¬G.label z
  /-- Each old internal label has an incoming PD link from r or later. -/
  ancestor : ∀ z, H z → G.label z →
    ∃ s p, Link G s p ∧ p.x = z ∧ G.rank r ≤ G.rank s

variable {G : Frame V} (m : Merge G)

/-- The exact crossing graph may change. The following implication only
requires equality on old inside-inside, outside-outside and protected pairs. -/
structure Switch (m : Merge G) (g : V) (D : V → V → Prop) : Prop where
  entrance : m.H g
  legal : ∃ p, Link G m.r p ∧ p.y = g
  empty : ∀ y, m.H y → ¬ D m.r y
  changed : ∀ z y, ¬ (D z y ↔ G.edge z y) →
      (¬m.H z ∧ m.H y ∧ G.edge z g ∧ G.edge m.r y) ∨
      (m.H z ∧ ¬m.H y ∧ G.edge y g ∧ G.edge m.r z)

variable {g : V} {D : V → V → Prop}

def afterEdge (m : Merge G) (g : V) (D : V → V → Prop) :
    Vertex V → Vertex V → Prop
  | .old z,.old y => D z y
  | .old z,.bud | .bud,.old z => ¬m.H z ∧ G.edge z g
  | .tip,.old y | .old y,.tip => m.H y ∧ G.edge m.r y
  | .tip,.bud | .bud,.tip => True
  | _,_ => False

open scoped Classical in
noncomputable def bumped (m : Merge G) : Vertex V → Nat
  | .old z => if G.label z then
               2*G.rank z else 2*(m.cap+m.late z)
  | .tip => 2*G.rank m.r+1
  | .bud => 0

noncomputable def after (g : V) (D : V → V → Prop) : Frame (Vertex V) where
  edge := afterEdge m g D
  label := fun z => match z with
    | .old x => G.label x ∨ m.fresh x
    | .tip => True
    | .bud => False
  rank := bumped m
  input := fun xs => xs = [.bud] ∨ ∃ ys, xs = ys.map old ∧ G.input ys
  output := fun xs => xs = [.tip] ∨ (∃ ys, xs = ys.map old ∧ G.output ys) ∨
                         ∃ x, m.fresh x ∧ xs = .tip :: (m.routes x).map old
  pair := fun x y => match x,y with
    | .bud,.tip => True
    | .old v,.old w => G.pair v w
    | _,_ => False
  before := fun xs z => ∃ ys w, xs = ys.map old ∧ z = old w ∧ G.before ys w

theorem old_rank (z : V) (hz : G.label z) :
    (after m g D).rank (old z) = 2*G.rank z := by
  simp [after,bumped,hz]

theorem new_rank (z : V) (hz : m.fresh z) :
    (after m g D).rank (old z) = 2*(m.cap+m.late z) := by
  simp [after,bumped,m.newOnly z hz]

theorem old_only {z : V} (hl : (after m g D).label (old z))
    (early : (after m g D).rank (old z) < 2*m.cap) : G.label z := by
  rcases (show G.label z ∨ m.fresh z from hl) with h|h
  · exact h
  · rw [new_rank m z h] at early
    omega

theorem entry_mem {s : V} {p : Part V} (e : Link G s p) : p.y ∈ cells p := by
  apply List.mem_append.mpr
  exact .inl (List.mem_of_mem_head? (show p.y ∈ p.i.head? by rw [e.iy]; rfl))

theorem exit_mem {s : V} {p : Part V} (e : Link G s p) : p.x ∈ p.j :=
  List.mem_of_mem_getLast? (show p.x ∈ p.j.getLast? by rw [e.jx]; rfl)

theorem no_back (z : V) (hz : m.H z) (hl : G.label z) :
    G.rank m.r < G.rank z ∧ ¬G.edge m.r z := by
  obtain ⟨s,p,e,rfl,h⟩ := m.ancestor z hz hl
  have := e.order
  refine ⟨by omega,?_⟩
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · have es := m.inj s e.fromLabel eq.symm
    subst s
    exact e.pd4j _ (exit_mem e)
  · exact e.pd3 m.r m.rl lt _ (List.mem_append.mpr (.inr (exit_mem e)))

variable {m} (u : Switch m g D)
include u

theorem prior {z : V} (lz : G.label z) (hz : G.rank z < G.rank m.r) : ¬G.edge z g := by
  obtain ⟨p,h,e⟩ := u.legal
  rw [←e]
  exact h.pd3 z lz hz _ (entry_mem h)

theorem internal {z w : V} (lz : G.label z) (hz : m.H z) : D z w ↔ G.edge z w := by
  apply Classical.byContradiction
  intro ne
  rcases u.changed z w ne with h|h
  · exact h.1 hz
  · exact (no_back m z hz lz).2 h.2.2.2

/-- Earlier senders cannot acquire an edge into a protected prefix.
The two cases depend on their relation to r, not on which entrance is chosen. -/
theorem keeps_pd3 {s z w : V} {p : Part V} (h : Link G s p)
    (lz : G.label z) (hz : G.rank z < G.rank s) (hw : w ∈ cells p) : ¬D z w := by
  intro edge
  have ne : ¬ (D z w ↔ G.edge z w) := fun iff => h.pd3 z lz hz w hw (iff.mp edge)
  rcases u.changed z w ne with he|he
  · by_cases before : G.rank z < G.rank m.r
    · exact prior u lz before he.2.2.1
    · exact h.pd3 _ m.rl (by omega) _ hw he.2.2.2
  · exact (no_back m z he.1 lz).2 he.2.2.2

theorem keeps_pd4 {s w : V} {p : Part V} (h : Link G s p)
    (hw : w ∈ cells p) (no : ¬ G.edge s w) : ¬ D s w := by
  intro edge
  rcases u.changed s w (fun iff => no (iff.mp edge)) with he|he
  · rcases Nat.lt_trichotomy (G.rank s) (G.rank m.r) with lt|eq|gt
    · exact prior u h.fromLabel lt he.2.2.1
    · have e := m.inj s h.fromLabel eq
      subst s
      exact u.empty _ he.2.1 edge
    · exact h.pd3 _ m.rl gt _ hw he.2.2.2
  · exact (no_back m s he.1 h.fromLabel).2 he.2.2.2


omit u in
theorem lift_cells (p : Part V) : cells (liftP p) = (cells p).map old := by
  simp [cells,liftP]

omit u in
theorem unmap {xs ys : List V} (e : xs.map old = ys.map old) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using e.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at e
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,Vertex.old.injEq] at e
      rw [e.1,ih e.2]

/- All PD0 and PD2 clauses are transported directly. A sender is allowed
to change (the new tip replaces the old exterior r at the first crossing). -/
omit u in
theorem relabel {s : V} {p : Part V} {v : Vertex V} (h : Link G s p)
    (lab : (after m g D).label v)
    (ord : (after m g D).rank v < (after m g D).rank (old p.x))
    (one : (after m g D).edge v (old p.y))
    (three : ∀ z, (after m g D).label z → (after m g D).rank z < (after m g D).rank v →
      ∀ w ∈ cells p, ¬(after m g D).edge z (old w))
    (four : ∀ w ∈ cells p, ¬G.edge s w → ¬(after m g D).edge v (old w)) :
    Link (after m g D) v (liftP p) := by
  refine ⟨lab,Or.inl h.toLabel,ord,?_,?_,?_,?_,.inr ⟨p.i,rfl,h.pd0i⟩,
    .inr (.inl ⟨p.j,rfl,h.pd0j⟩),one,h.pd2,?_,?_,?_⟩
  · simp [liftP,h.iy]
  · simp [liftP,h.il]
  · simp [liftP,h.jf]
  · simp [liftP,h.jx]
  · intro z lz hz w hw
    rw [lift_cells] at hw
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    exact three z lz hz k hk
  · intro w hw
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    exact four k (List.mem_append.mpr (.inr hk)) (h.pd4j _ hk)
  · intro w hw hb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    obtain ⟨ys,v,he,hv,hb⟩ := hb
    have eq : p.i = ys := unmap he
    cases hv
    subst ys
    exact four k (List.mem_append.mpr (.inl hk)) (h.pd4i _ hk hb)

theorem retain {s : V} {p : Part V} (h : Link G s p) (safe : m.H s ∨ ¬m.H p.y) :
    Link (after m g D) (old s) (liftP p) := by
  apply relabel (m:=m) (g:=g) (D:=D) (v:=old s) h (Or.inl h.fromLabel)
  · rw [old_rank m _ h.fromLabel, old_rank m _ h.toLabel]
    have := h.order
    omega
  · change D s p.y
    by_cases hs : m.H s
    · exact (internal u h.fromLabel hs).mpr h.pd1
    · apply Classical.byContradiction
      intro ne
      rcases u.changed s p.y (fun iff => ne (iff.mpr h.pd1)) with he|he
      · exact safe.resolve_left hs he.2.1
      · exact hs he.1
  · intro z lz hz w hw
    rw [old_rank m _ h.fromLabel] at hz
    cases z with
    | bud => exact False.elim lz
    | tip =>
      change 2*G.rank m.r+1 < _ at hz
      exact fun edge => h.pd3 _ m.rl (by omega) _ hw edge.2
    | old z =>
      have := m.bound s h.fromLabel
      have oldz := old_only m lz (by omega)
      rw [old_rank m _ oldz] at hz
      exact keeps_pd3 u h oldz (by omega) hw
  · intro _ hw no
    exact keeps_pd4 u h hw no

theorem replace_row {p : Part V} (h : Link G m.r p) (entry : ∀ w ∈ cells p, m.H w) :
    Link (after m g D) tip (liftP p) := by
  apply relabel (m:=m) (g:=g) (D:=D) (v:=tip) h trivial
  · rw [old_rank m _ h.toLabel]
    change 2*G.rank m.r+1 < _
    have := h.order
    omega
  · exact ⟨entry _ (entry_mem h),h.pd1⟩
  · intro z lz hz w hw
    change _ < 2*G.rank m.r+1 at hz
    cases z with
    | bud => exact False.elim lz
    | tip => exact False.elim ((Nat.lt_irrefl _) hz)
    | old z =>
      have := m.bound m.r m.rl
      have oldz := old_only m lz (by omega)
      rw [old_rank m _ oldz] at hz
      by_cases lt : G.rank z < G.rank m.r
      · exact keeps_pd3 u h oldz lt hw
      · have eq := m.inj z oldz (by omega)
        subst z
        exact u.empty w (entry _ hw)
  · exact fun _ _ no edge => no edge.2


omit u in
theorem old_of_early {z : Vertex V} (hz : (after m g D).label z)
    (hr : (after m g D).rank z < (after m g D).rank (old m.r)) :
    ∃ w, z = old w ∧ G.label w ∧ G.rank w < G.rank m.r := by
  rw [old_rank m _ m.rl] at hr
  cases z with
  | bud => exact False.elim hz
  | tip => change 2*G.rank m.r+1 < _ at hr; omega
  | old w =>
    have := m.bound m.r m.rl
    have h := old_only m hz (by omega)
    rw [old_rank m _ h] at hr
    exact ⟨w,rfl,h,by omega⟩

theorem no_early {z : Vertex V} (hz : (after m g D).label z)
    (hr : (after m g D).rank z < (after m g D).rank (old m.r)) :
    ¬ (after m g D).edge z bud ∧ ¬ (after m g D).edge z tip := by
  obtain ⟨w,rfl,lw,hw⟩ := old_of_early hz hr
  exact ⟨fun e => prior u lw hw e.2,fun e => (no_back m w e.1 lw).2 e.2⟩

theorem pair_tight : (after m g D).edge (old m.r) bud := by
  obtain ⟨p,h,e⟩ := u.legal
  exact ⟨m.outside,e ▸ h.pd1⟩

def unitPart (V : Type) : Part (Vertex V) := ⟨bud,[bud],bud,tip,[tip],tip⟩

theorem bud_tip : Link (after m g D) (old m.r) (unitPart V) := by
  refine ⟨Or.inl m.rl,trivial,?_,rfl,rfl,rfl,rfl,Or.inl rfl,Or.inl rfl,
    pair_tight u,trivial,?_,?_,?_⟩
  · rw [old_rank m _ m.rl]
    exact Nat.lt_succ_self _
  · intro z lz hz w hw
    obtain ⟨bud0,tip0⟩ := no_early u lz hz
    simp [cells,unitPart] at hw
    rcases hw with rfl|rfl
    · exact bud0
    · exact tip0
  · intro w hw
    have e : w = tip := List.mem_singleton.mp hw
    subst w
    exact fun e => m.outside e.1
  · intro w _ hb
    obtain ⟨ys,_,e,_⟩ := hb
    change [bud] = ys.map old at e
    cases ys <;> simp at e

/-- Old-child shielding is inherited from a previous PD link whenever
the queried point belongs to the traversed part of the child. -/
def Shield (G : Frame V) (r w : V) :=
  ∀ z, G.label z → G.rank z < G.rank r → ¬G.edge z w

omit u in
theorem shield_link {r s w : V} {p : Part V} (h : Link G s p)
    (hs : G.rank r ≤ G.rank s) (hw : w ∈ cells p) : Shield G r w :=
  fun z lz hz => h.pd3 z lz (Nat.lt_of_lt_of_le hz hs) w hw

omit u in
theorem shield_tail {r s t : V} {xs : List V} (h : Tail G s xs t)
    (hs : G.rank r ≤ G.rank s) : ∀ w ∈ xs, Shield G r w := by
  induction h with
  | stop => simp
  | next e _ ih =>
    intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact shield_link e hs h
    · exact ih (Nat.le_trans hs (Nat.le_of_lt e.order)) w h

theorem protected_earlier {w : V} (hw : m.H w) (sh : Shield G m.r w)
    {z : Vertex V} (lz : (after m g D).label z)
    (hz : (after m g D).rank z < (after m g D).rank (old m.r)) :
    ¬(after m g D).edge z (old w) := by
  obtain ⟨v,rfl,lv,hv⟩ := old_of_early lz hz
  intro edge
  rcases u.changed v w (fun iff => sh v lv hv (iff.mp edge)) with he|he
  · exact prior u lv hv he.2.2.1
  · exact he.2.1 hw

def newPart (m : Merge G) (x : V) : Part (Vertex V) :=
  ⟨bud,[bud],bud,tip,tip::(m.routes x).map old,old x⟩

theorem new_link {x : V} (hx : m.fresh x)
    (last : (m.routes x).getLast? = some x)
    (inside : ∀ w ∈ m.routes x, m.H w)
    (shield : ∀ w ∈ m.routes x, Shield G m.r w) :
    Link (after m g D) (old m.r) (newPart m x) := by
  refine ⟨Or.inl m.rl,Or.inr hx,?_,rfl,rfl,rfl,?_,Or.inl rfl,
    Or.inr (Or.inr ⟨x,hx,rfl⟩),pair_tight u,trivial,?_,?_,?_⟩
  · change _ < (after m g D).rank (old x)
    rw [old_rank m _ m.rl,new_rank m _ hx]
    have := m.bound m.r m.rl
    omega
  · change (tip :: (m.routes x).map old).getLast? = _
    cases hc : m.routes x with
    | nil => simp [hc] at last
    | cons k ks =>
      rw [hc] at last
      change ((k::ks).map old).getLast? = _
      rw [List.getLast?_map,last]
      rfl
  · intro z lz hz w hw
    obtain ⟨bud0,tip0⟩ := no_early u lz hz
    simp only [newPart,cells,List.singleton_append,List.mem_cons] at hw
    rcases hw with rfl|rfl|hw
    · exact bud0
    · exact tip0
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
      exact protected_earlier u (inside k hk) (shield k hk) lz hz
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact fun he => m.outside he.1
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
      exact u.empty k (inside k hk)
  · intro w _ hb
    obtain ⟨ys,_,e,_⟩ := hb
    change [bud] = ys.map old at e
    cases ys <;> simp at e

omit u in
theorem join {s x t : V} {xs ys : List V} (h : Tail G s xs x) (k : Tail G x ys t) :
    Tail G s (xs++ys) t := by
  induction h with
  | stop => exact k
  | next e _ ih =>
    rw [List.append_assoc]
    exact .next e (ih k)

theorem untouched {s t : V} {xs : List V} (h : Tail G s xs t)
    (out : ∀ w ∈ xs, ¬m.H w) :
    Tail (after m g D) (old s) (xs.map old) (old t) := by
  induction h with
  | stop => exact .stop _
  | @next s p rest t e _ ih =>
    have z : ¬m.H p.y := out _ (List.mem_append.mpr (.inl (entry_mem e)))
    rw [List.map_append,←lift_cells]
    exact .next (retain u e (.inr z)) (ih fun w hw => out _ (List.mem_append.mpr (.inr hw)))

theorem suffix {s t : V} {xs : List V} (h : Tail G s xs t)
    (hs : m.H s) (one : xs.Pairwise (fun i j => m.H j → m.H i)) :
    Tail (after m g D) (old s) (xs.map old) (old t) := by
  induction h with
  | stop => exact .stop _
  | @next s p rest t e h ih =>
    obtain ⟨_,pw,cross⟩ := List.pairwise_append.mp one
    rw [List.map_append,←lift_cells]
    apply Tail.next (retain u e (.inl hs))
    by_cases hx : m.H p.x
    · exact ih hx pw
    · exact untouched u h fun w hw h' =>
        hx (cross p.x (List.mem_append.mpr (.inr (exit_mem e))) w hw h')

/-- Old paths ending after their unique visit to H receive b,t and
keep their previous terminal. The two outside pieces may both be empty. -/
theorem splice {s t : V} {xs ys : List V} {p : Part V}
    (pre : Tail G s xs m.r) (out : ∀ w ∈ xs, ¬m.H w)
    (e : Link G m.r p) (into : ∀ w ∈ cells p, m.H w)
    (rest : Tail G p.x ys t) (one : ys.Pairwise (fun i j => m.H j → m.H i)) :
    Tail (after m g D) (old s)
      (xs.map old ++ bud::tip::(cells p ++ ys).map old) (old t) := by
  have hi := into p.x (List.mem_append.mpr (.inr (exit_mem e)))
  apply join (untouched u pre out)
  rw [List.map_append,←lift_cells]
  exact .next (bud_tip u) (.next (replace_row u e into) (suffix u rest hi one))

theorem new_tip {s : V} {xs : List V}
    (pre : Tail G s xs m.r) (out : ∀ w ∈ xs, ¬m.H w) :
    Tail (after m g D) (old s) (xs.map old ++ [bud,tip]) tip :=
  join (untouched u pre out) (.next (bud_tip u) (.stop _))

theorem newly_labelled {s x : V} {xs : List V}
    (pre : Tail G s xs m.r) (out : ∀ w ∈ xs, ¬m.H w)
    (hx : m.fresh x) (last : (m.routes x).getLast? = some x)
    (inside : ∀ w ∈ m.routes x, m.H w)
    (shield : ∀ w ∈ m.routes x, Shield G m.r w) :
    Tail (after m g D) (old s)
      (xs.map old ++ bud::tip::(m.routes x).map old) (old x) := by
  apply join (untouched u pre out)
  have h := Tail.next (new_link u hx last inside shield) (.stop _)
  simpa [cells,newPart] using h


omit u

section Matrix
variable {F P K : Type} [Field F] [IntModule P] [DecidableEq P] [LE P]
    [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {h : V → P} {A : V → V → F} {S : K → V → Bool}
    {w : K → P} {cs : List K}

/-- The symmetric extension of the old tight matrix may store equal
or merely support-equivalent entries in transposed positions. The crossing
update always reads the outside-to-inside rectangle. -/
def changedGraph (H : V → Prop) (T C : V → V → F) (z y : V) :=
  (¬H z ∧ H y ∧ C z y ≠ 0) ∨ (H z ∧ ¬H y ∧ C y z ≠ 0) ∨
    ((H z ↔ H y) ∧ T z y ≠ 0)

def physical (m : Merge G) (Q : V → V → P) (h : V → P) (A : V → V → F) (g : V) :=
  changedGraph m.H (tight Q h A) (tight Q h (partialStep Q h A m.r g))

structure Input (G : Frame V) (m : Merge G) (S : K → V → Bool) (w : K → P)
    (cs : List K) (h : V → P) (A : V → V → F) : Prop where
  symm : ∀ z y, G.edge z y ↔ G.edge y z
  table : ∀ z y, G.edge z y ↔ tight (sep S w cs) h A z y ≠ 0
  feas : Feasible (sep S w cs) h A
  nest : ∀ j ∈ cs, Nested m.H (S j)

variable (inp : Input G m S w cs h A)
include inp

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem active_pivot {p : Part V} (l : Link G m.r p) :
    pivot (sep S w cs) h A m.r p.y := by
  have nz := (inp.table _ _).mp l.pd1
  unfold tight at nz
  split at nz
  · exact ⟨by assumption,nz⟩
  · contradiction

theorem switch_of_link {p : Part V} (l : Link G m.r p) (inside : m.H p.y) :
    Switch m p.y (physical m (sep S w cs) h A p.y) := by
  let T := tight (sep S w cs) h A
  let B := tight (sep S w cs) h (partialStep (sep S w cs) h A m.r p.y)
  have hp := active_pivot inp l
  have pe : ∀ z y, ¬m.H z → m.H y → ¬(B z y ≠ 0 ↔ G.edge z y) →
      G.edge z p.y ∧ G.edge m.r y := by
    intro z y hz hy ne
    have keep : T z p.y = 0 ∨ T m.r y = 0 → False := by
      intro blocked
      have eq : B z y = T z y := unaffected inp.feas (rectangle inp.nest m.outside hz inside hy) hp blocked
      exact ne (eq ▸ (inp.table z y).symm)
    exact ⟨(inp.table _ _).mpr (fun he => keep (.inl he)),
           (inp.table _ _).mpr (fun he => keep (.inr he))⟩
  refine ⟨inside,⟨p,l,rfl⟩,?_,?_⟩
  · intro y hy
    have ht := (inp.table _ _).mp l.pd1
    have he : B m.r y = 0 := ((exchange inp.feas
      (rectangle inp.nest m.outside m.outside inside hy) hp).2).trans
        (clear (z:=m.r) ht).1
    change ¬changedGraph m.H T B m.r y
    simp [changedGraph,m.outside,hy,he]
  · intro z y ne
    change ¬ (changedGraph m.H T B z y ↔ G.edge z y) at ne
    by_cases hz : m.H z <;> by_cases hy : m.H y
    · exfalso
      apply ne
      simpa [changedGraph,hz,hy] using (inp.table z y).symm
    · refine .inr ⟨hz,hy,pe y z hy hz ?_⟩
      simpa [changedGraph,hz,hy,←inp.symm y z] using ne
    · exact .inl ⟨hz,hy,pe z y hz hy (by simpa [changedGraph,hz,hy] using ne)⟩
    · exfalso
      apply ne
      simpa [changedGraph,hz,hy] using (inp.table z y).symm

theorem by_marks {p q : Part V} (left : Link G m.r p) (right : Link G m.r q)
    (hp : m.H p.y) (hq : m.H q.y) (s : V → ParityForecast.Cell F V) :
    let c := select s p.y q.y
    Switch m c (physical m (sep S w cs) h A c) := by
  intro c
  have alt : c = p.y ∨ c = q.y := by
    unfold c select
    by_cases ha : (s p.y).flag = true <;> by_cases hb : (s q.y).flag = true <;> simp [ha,hb]
  rcases alt with e|e
  · rw [e]; exact switch_of_link inp left hp
  · rw [e]; exact switch_of_link inp right hq

end Matrix

/-- Establish the incoming-link premise directly from the old suffix
starting at r. Other child vertices may lie off the two main branches. -/
theorem last_link {r s z : V} {xs : List V} (h : Tail G s xs z)
    (ord : G.rank r ≤ G.rank s) (nonempty : xs ≠ []) :
    ∃ s p, Link G s p ∧ p.x = z ∧ G.rank r ≤ G.rank s := by
  induction h with
  | stop => contradiction
  | @next src p rest t e h ih =>
    by_cases h0 : rest = []
    · subst rest
      have eq : ∀ v w, Tail G v [] w → v = w := by
        intro v w h
        generalize he : ([] : List V) = ys at h
        cases h with
        | stop => rfl
        | @next v q suffix t f _ =>
          have hm := entry_mem f
          have hq : q.y ∈ ([] : List V) := he.symm ▸ List.mem_append.mpr (.inl hm)
          contradiction
      exact ⟨src,p,e,eq _ _ h,ord⟩
    · exact ih (Nat.le_trans ord (Nat.le_of_lt e.order)) h0

theorem tip_slot (m : Merge G) (g : V) (D : V → V → Prop) :
    (after m g D).rank tip = (after m g D).rank (old m.r) + 1 := by
  rw [old_rank m _ m.rl]; rfl

theorem before_fresh (m : Merge G) (g : V) (D : V → V → Prop) {v t : V}
    (lv : G.label v) (ht : m.fresh t) :
    (after m g D).rank (old v) < (after m g D).rank (old t) ∧
    (after m g D).rank tip < (after m g D).rank (old t) := by
  rw [old_rank m _ lv,new_rank m _ ht,tip_slot,old_rank m _ m.rl]
  have := m.bound v lv
  have := m.bound m.r m.rl
  omega

theorem normalize_label {z : Vertex V} (lz : (after m g D).label z)
    (hz : (after m g D).rank z < 2 * m.cap) :
    z = tip ∨ ∃ v, z = old v ∧ G.label v := by
  cases z with
  | tip => exact .inl rfl
  | bud => exact False.elim lz
  | old i => exact .inr ⟨i,rfl,old_only m lz hz⟩

theorem strict_order (m : Merge G) (g : V) (D : V → V → Prop)
    (strict : ∀ s t, G.label s → G.label t → G.rank s = G.rank t → s = t)
    (late : ∀ s t, m.fresh s → m.fresh t → m.late s = m.late t → s = t)
    {z y : Vertex V} (lz : (after m g D).label z) (ly : (after m g D).label y)
    (he : (after m g D).rank z = (after m g D).rank y) : z = y := by
  by_cases h : (after m g D).rank z < 2*m.cap
  · have h' : (after m g D).rank y < 2*m.cap := he ▸ h
    rcases normalize_label lz h with rfl|⟨i,rfl,hi⟩ <;>
      rcases normalize_label ly h' with rfl|⟨j,rfl,hj⟩
    · rfl
    · rw [tip_slot,old_rank m _ m.rl,old_rank m _ hj] at he
      omega
    · rw [tip_slot,old_rank m _ m.rl,old_rank m _ hi] at he
      omega
    · rw [old_rank m _ hi,old_rank m _ hj] at he
      rw [strict _ _ hi hj (by omega)]
  · have fresh : ∀ t, (after m g D).label t → 2*m.cap ≤ (after m g D).rank t →
        ∃ i, t = old i ∧ m.fresh i := by
      intro t lt ht
      cases t with
      | bud => exact False.elim lt
      | tip =>
        rw [tip_slot,old_rank m _ m.rl] at ht
        have := m.bound m.r m.rl
        omega
      | old i =>
        rcases (show G.label i ∨ m.fresh i from lt) with hi|hi
        · rw [old_rank m _ hi] at ht
          have := m.bound _ hi
          omega
        · exact ⟨i,rfl,hi⟩
    obtain ⟨i,rfl,hi⟩ := fresh z lz (by omega)
    obtain ⟨j,rfl,hj⟩ := fresh y ly (by omega)
    rw [new_rank m _ hi,new_rank m _ hj] at he
    rw [late _ _ hi hj (by omega)]

include u

/-- A disjoint unit keeps the previous shield, including the newly
inserted tip. Thus only the new unit has to be dealt with afresh. -/
theorem exterior {p w : V} (lp : G.label p) (hw : ¬m.H w)
    (sh : Shield G p w) : Shield (after m g D) (old p) (old w) := by
  intro z lz hz
  rw [old_rank m _ lp] at hz
  have := m.bound _ lp
  rcases normalize_label lz (by omega) with rfl|⟨v,rfl,lv⟩
  · exact fun he => hw he.1
  · rw [old_rank m _ lv] at hz
    intro edge
    rcases u.changed v w (fun iff => sh v lv (by omega) (iff.mp edge)) with e|e
    · exact hw e.2.1
    · exact (no_back m v e.1 lv).2 e.2.2.2

/-- Closure for a newly formed parent, including previously untraversed
vertices of children which had their own old shielding relation. -/
theorem block_shield
    (incoming : ∀ w, m.H w → ∃ p, G.rank m.r ≤ G.rank p ∧ Shield G p w) :
    ∀ y, (y = bud ∨ y = tip ∨ ∃ w, y = old w ∧ m.H w) →
      Shield (after m g D) (old m.r) y := by
  intro y hy z lz hz
  rcases hy with rfl|rfl|⟨w,rfl,hw⟩
  · exact (no_early u lz hz).1
  · exact (no_early u lz hz).2
  · obtain ⟨p,hp,sh⟩ := incoming w hw
    exact protected_earlier u hw (fun i li hi => sh _ li (Nat.lt_of_lt_of_le hi hp)) lz hz

/-- The two old branches pay for all route vertices except those
newly taken from a child not traversed at the chosen exit. -/
theorem two_branches {s x v1 v2 : V} {xs vs ws : List V}
    (pre : Tail G s xs m.r) (out : ∀ w ∈ xs, ¬m.H w)
    (first : Tail G m.r vs v1) (second : Tail G m.r ws v2)
    (hx : m.fresh x) (last : (m.routes x).getLast? = some x)
    (inside : ∀ w ∈ m.routes x, m.H w)
    (extra : ∀ w ∈ m.routes x, w ∉ vs → w ∉ ws →
      ∃ p, G.rank m.r ≤ G.rank p ∧ Shield G p w) :
    Tail (after m g D) (old s)
      (xs.map old ++ bud::tip::(m.routes x).map old) (old x) := by
  apply newly_labelled u pre out hx last inside
  intro w hw
  by_cases hv : w ∈ vs
  · exact shield_tail first (Nat.le_refl _) _ hv
  by_cases h' : w ∈ ws
  · exact shield_tail second (Nat.le_refl _) _ h'
  obtain ⟨p,hp,sh⟩ := extra w hw hv h'
  exact fun i li hi => sh i li (Nat.lt_of_lt_of_le hi hp)


omit u
section Test
open ParityF3

/-- Two ordinary entering pieces 0→3,1 and 0→4,2.
The endpoints 1 and 2 are joined. The second entrance is marked. -/
def toyEdge (x y : Nat) :=
  (x=0 ∧ (y=3 ∨ y=4)) ∨ (y=0 ∧ (x=3 ∨ x=4)) ∨ (x=1 ∧ y=2) ∨ (x=2 ∧ y=1)

def toy : Frame Nat where
  edge := toyEdge
  label := fun x => x ≤ 2
  rank := id
  input := fun xs => xs.length = 1
  output := fun xs => xs.length = 1
  pair := fun a b => a = b+2
  before := fun _ _ => False

def testPart (x : Nat) : Part Nat := ⟨x+2,[x+2],x+2,x,[x],x⟩

theorem enters {x : Nat} (hx : x=1 ∨ x=2) : Link toy 0 (testPart x) := by
  constructor <;> simp [testPart,toy,toyEdge] <;> omega

def testMerge : Merge toy where
  r := 0
  H := fun z => 1 ≤ z ∧ z ≤ 4
  outside := by simp
  rl := by simp [toy]
  cap := 3
  bound := by simp [toy]; omega
  inj := by simp [toy]
  routes := fun x => if x=3 then [4,2,1,3] else [3,1,2,4]
  fresh := fun x => x=3 ∨ x=4
  late := id
  newOnly := by simp [toy]
  ancestor := by
    intro z hz lz
    change z ≤ 2 at lz
    have : z=1 ∨ z=2 := by omega
    exact ⟨0,testPart z,enters this,rfl,Nat.le_refl _⟩

def toyMatrix (x y : Nat) : F3 :=
  if (x=0 ∧ (y=3 ∨ y=4)) ∨ (y=0 ∧ (x=3 ∨ x=4)) ∨ (x=1 ∧ y=2) ∨ (x=2 ∧ y=1)
  then 1 else 0

def toyGraph := physical testMerge (fun _ _ => (0:Int)) (fun _ => 0) toyMatrix 4

theorem local_test : Switch testMerge 4 toyGraph := by
  have inp : Input toy testMerge (fun (_ : Nat) _ => false) (fun _ => (0:Int)) []
      (fun _ => 0) toyMatrix := by
    constructor
    · intro z y
      simp only [toy,toyEdge]
      grind
    · intro z y
      change toyEdge z y ↔ _
      unfold tight toyMatrix toyEdge
      simp only [sep,Int.add_zero,if_true]
      split <;> simp_all [show (1:F3) ≠ 0 by decide]
    · intro i j _
      simp [sep]
    · simp
  exact by_marks inp (enters (x:=1) (.inl rfl)) (enters (x:=2) (.inr rfl))
    (by simp [testPart,testMerge]) (by simp [testPart,testMerge]) (ParityForecast.initial [4])

theorem fresh_test : Tail (after testMerge 4 toyGraph) (old 0)
    [bud,tip,old 4,old 2,old 1,old 3] (old 3) := by
  have l : Tail toy 0 [3,1] 1 :=
    .next (enters (x:=1) (.inl rfl)) (.stop _)
  have r : Tail toy 0 [4,2] 2 :=
    .next (enters (x:=2) (.inr rfl)) (.stop _)
  exact two_branches local_test (.stop _) (by simp) l r (x:=3) (.inl rfl) rfl
    (by simp [testMerge])
    (by simp [testMerge])

theorem retained_test : Tail (after testMerge 4 toyGraph) (old 0)
    [bud,tip,old 3,old 1] (old 1) :=
  splice local_test (.stop _) (by simp) (enters (x:=1) (.inl rfl))
    (by simp [cells,testPart,testMerge]) (.stop _) (by simp)

end Test

#print axioms old_rank
#print axioms new_rank
#print axioms old_only
#print axioms entry_mem
#print axioms exit_mem
#print axioms no_back
#print axioms prior
#print axioms internal
#print axioms keeps_pd3
#print axioms keeps_pd4
#print axioms lift_cells
#print axioms unmap
#print axioms relabel
#print axioms retain
#print axioms replace_row
#print axioms old_of_early
#print axioms no_early
#print axioms pair_tight
#print axioms bud_tip
#print axioms shield_link
#print axioms shield_tail
#print axioms protected_earlier
#print axioms new_link
#print axioms join
#print axioms untouched
#print axioms suffix
#print axioms splice
#print axioms new_tip
#print axioms newly_labelled
#print axioms active_pivot
#print axioms switch_of_link
#print axioms by_marks
#print axioms last_link
#print axioms tip_slot
#print axioms before_fresh
#print axioms normalize_label
#print axioms strict_order
#print axioms exterior
#print axioms block_shield
#print axioms two_branches
#print axioms enters
#print axioms local_test
#print axioms fresh_test
#print axioms retained_test
end ParityPD
