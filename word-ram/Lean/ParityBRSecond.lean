import ParityBRChain
import ParityPD

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
IK Lemma 8.5, Case 2, for a path with already labelled final vertex.
Use the actual PD links, including their two exclusion tests. Each J is
accompanied by its own BR5 statement. The last J need not be a positive
cut, an important difference from Case 1. An earlier J may even contain
a later candidate if the J itself is separated by a positive cut.
-/
namespace ParityBRSecond
open ParityBR ParityBRChain ParityPD

variable {V : Type} {F : Frame V} {G : Graph V} {W J I us : List V}
  {v x : V} {p : Part V} {boundary Z past mark : V → Prop} {m : V → V}

def late (F : Frame V) (B : V → Prop) (x i : V) :=
  B i ∧ F.rank x ≤ F.rank i

/-- A sending piece. 'port' is its old boundary, possibly larger than
the actual nonzero exits. 'br5' uses the old order, read in frame ranks. -/
structure Sender (F : Frame V) (G : Graph V) (W : List V)
    (boundary : V → Prop) (J : List V) (v : V) where
  port : V → Prop
  member : v ∈ J
  label : ∀ i ∈ J, port i → F.label i
  inherits : ∀ i ∈ J, boundary i → port i
  exit : ∀ i ∈ J, ∀ j ∈ W, j ∉ J → G.edge i j →
    port i ∨ F.label i ∧ F.rank i < F.rank v
  isolated : ∀ c, G.pos c → ∀ i ∈ J, c i → ∀ y ∈ W, c y → y ∈ J
  br5 : Only G J v (late F port v)

def ClosedAt (G : Graph V) (W J : List V) :=
  J.Nodup ∧ J.length % 2 = 1 ∧ OneCut G W J

def Before (F : Frame V) (J : List V) (B : V → Prop) (x : V) :=
  ∀ i ∈ J, B i → F.rank i < F.rank x

/-- 'batch k' records when the ordinary label k was enqueued, not its
possibly shifted position following tip insertions. -/
theorem from_batches (batch : V → Nat) (assigned : ∀ i ∈ J, boundary i → batch i ≤ batch v)
    (follows : batch v < batch x)
    (order : ∀ i ∈ J, boundary i → batch i < batch x → F.rank i < F.rank x) :
    Before F J boundary x :=
  fun i hi bi => order i hi bi (Nat.lt_of_le_of_lt (assigned i hi bi) follows)

theorem old_order [DecidableEq V] {ord : List V} {port : V → Prop}
    (br : Only G J v (fun i => port i ∧ ord.idxOf v ≤ ord.idxOf i))
    (ranks : ∀ i ∈ J, port i → F.rank v ≤ F.rank i → ord.idxOf v ≤ ord.idxOf i) :
    Only G J v (late F port v) := by
  intro E ok
  apply br E
  intro i hi
  obtain ⟨a,b,c⟩ := ok i hi
  exact ⟨a,b,ranks i a b c⟩

variable [DecidableEq V]

structure Receiver (F : Frame V) (G : Graph V) (W : List V) (p : Part V) where
  exit : V → Prop
  ord : List V
  gate : Gate G W p.i ord p.y exit
  outside : ∀ i ∈ p.i, ∀ j ∈ W, j ∉ p.i → Link F j p → G.edge j i → exit i
  before : ∀ i ∈ p.i, exit i → ord.idxOf i < ord.idxOf p.y → F.before p.i i

/-- Decorated path. No axiom on future answers or future matching mates. -/
inductive Route (F : Frame V) (G : Graph V) (W : List V) (B : V → Prop)
    (law : V → List V → V → Part V → Prop) :
    List V → V → List V → V → Prop where
  | stop {J : List V} {x : V} (s : Sender F G W B J x) : Route F G W B law J x [] x
  | next {J : List V} {v : V} {p : Part V} {us : List V} {x : V} (s : Sender F G W B J v) (e : Link F v p)
      (i : Receiver F G W p) (good : law x J v p) (r : Route F G W B law p.j p.x us x) :
      Route F G W B law J v (cells p ++ us) x

theorem path {law : V → List V → V → Part V → Prop} (r : Route F G W boundary law J v us x) : Tail F v us x := by
  induction r with
  | stop => exact .stop _
  | next _ e _ _ _ ih => exact .next e ih

omit [DecidableEq V] in
theorem increasing (r : Tail F v us x) : F.rank v ≤ F.rank x := by
  induction r with
  | stop => exact Nat.le_refl _
  | next e _ ih => exact Nat.le_trans (Nat.le_of_lt e.order) ih

/- All forward arcs to the next I or beyond are controlled by one Link
and the ensuing Tail. The second alternative covers a disjoint branch
shielded by a strictly later sender. -/
omit [DecidableEq V] in
theorem forward (e : Link F v p) (r : Tail F p.x us x) {j : V}
    (mem : j ∈ cells p ++ us ∨ ∃ t, F.rank v < F.rank t ∧ Shield F t j) :
    Shield F v j ∧ (F.edge v j → j ∈ p.i ∧ ¬F.before p.i j) := by
  rcases mem with h|⟨t,lt,sh⟩
  · rcases List.mem_append.mp h with a|a
    · refine ⟨shield_link e (Nat.le_refl _) a,?_⟩
      intro hj
      have hi := (List.mem_append.mp a).resolve_right (fun h => e.pd4j _ h hj)
      exact ⟨hi,fun hb => e.pd4i j hi hb hj⟩
    · have sh := shield_tail r (Nat.le_refl _) j a
      exact ⟨fun z l lt => sh z l (Nat.lt_trans lt e.order),
        fun hx => False.elim (sh _ e.fromLabel e.order hx)⟩
  · exact ⟨fun z l lt' => sh z l (Nat.lt_trans lt' lt),
      fun hx => False.elim (sh _ e.fromLabel lt hx)⟩

/-- This builds the PD premise of a Stage. Only the old boundary data,
PD3, PD4 and the positions of the competing branch are used. -/
theorem exclusions (eq : G.edge = F.edge)
    (d : Sender F G W boundary J v) (e : Link F v p)
    (i : Receiver F G W p) (r : Tail F p.x us x)
    (home : v ∈ W) (away : v ∉ p.i)
    (cover : ∀ j ∈ W, j ∉ J → ¬past j →
      j ∈ cells p ++ us ∨ ∃ t, F.rank v < F.rank t ∧ Shield F t j) :
    ∀ y ∈ J, ∀ j ∈ W, j ∉ J → ¬past j → G.edge y j →
      late F d.port v y ∧ (y = v → j ∈ p.i ∧ i.exit j ∧ i.ord.idxOf p.y ≤ i.ord.idxOf j) := by
  intro y hy j hj nj np edge
  obtain ⟨sh,here⟩ := forward e r (cover _ hj nj np)
  have old : F.edge y j := eq ▸ edge
  have ok := (d.exit y hy j hj nj edge).resolve_right (fun he => sh y he.1 he.2 old)
  have lab := d.label _ hy ok
  refine ⟨⟨ok,Nat.le_of_not_gt (fun lt => sh y lab lt old)⟩,?_⟩
  intro yv
  subst y
  obtain ⟨mem,notlt⟩ := here old
  have ex := i.outside j mem v home away e edge
  exact ⟨mem,ex,Nat.le_of_not_gt (fun lt => notlt (i.before j mem ex lt))⟩

def stage (eq : G.edge = F.edge)
    (d : Sender F G W boundary J v) (e : Link F v p)
    (i : Receiver F G W p) (r : Tail F p.x us x)
    (space : ∀ y ∈ J, y ∈ W ∧ ¬mark y ∧ ¬past y) (away : v ∉ p.i)
    (cover : ∀ j ∈ W, j ∉ J → ¬past j →
      j ∈ cells p ++ us ∨ ∃ t, F.rank v < F.rank t ∧ Shield F t j) :
    Stage G W mark past where
  J := J
  I := p.i
  v := v
  s := p.y
  ok := late F d.port v
  exit := i.exit
  ord := i.ord
  space := space
  isolated := d.isolated
  br5 := d.br5
  gate := i.gate
  distinct := away
  pd := exclusions eq d e i r (space v d.member).1 away cover

/-- Only an unshielded J needs the chronological batch condition. In a
singleton or positive J, the parity and exit quota rule out a late loss. -/
theorem no_loss (d : Sender F G W boundary J v) (earlier : F.rank v < F.rank x)
    (localData : Before F J boundary x ∨ ClosedAt G W J) (inc : J ⊆ W)
    (eligible : ∀ i, Z i → late F boundary x i)
    (allowed : Allowed G Z) (M : Match G (stays W Z) m) : ∀ i ∈ J, ¬Z i := by
  intro i hi hz
  obtain ⟨b,le⟩ := eligible i hz
  rcases localData with f|⟨nd,odd,cut⟩
  · exact Nat.not_le_of_lt (f i hi b) le
  · have restricted := strip M inc cut allowed nd odd (.inr ⟨hi,hz⟩)
    have only := d.br5 (fun y => y = i) (by
      intro y hy
      subst y
      exact ⟨hi,d.inherits _ hi b,Nat.le_trans (Nat.le_of_lt earlier) le⟩)
      (fun _ _ _ _ a b' => a.2.trans b'.2.symm) m restricted
    have iv := (only i).mp rfl
    rw [iv] at le
    omega


def remainder (W : List V) (past : V → Prop) (xs : List V) :=
  ∀ i, i ∈ xs ↔ i ∈ W ∧ ¬past i

def legal (F : Frame V) (G : Graph V) (W : List V) (B : V → Prop) (x : V)
    (J : List V) (_ : V) (_ : Part V) := Before F J B x ∨ ClosedAt G W J

omit [DecidableEq V] in
theorem separate {A B : List V} (h : (A ++ B).Nodup) {i : V} (h₁ : i ∈ A) : i ∉ B :=
  fun h₂ => (List.nodup_append.mp h).2.2 _ h₁ _ h₂ rfl

omit [DecidableEq V] in
theorem advance {I R : List V} (nd : (J ++ (I ++ R)).Nodup)
    (h : remainder W past (J ++ (I ++ R))) :
    remainder W (fun i => past i ∨ i ∈ J ∨ i ∈ I) R := by
  intro i
  constructor
  · intro hi
    have ir : i ∈ I ++ R := List.mem_append.mpr (.inr hi)
    have ⟨hw,hp⟩ := (h i).mp (List.mem_append.mpr (.inr ir))
    exact ⟨hw,fun q => q.elim hp (fun r => r.elim
      (fun h' => separate nd h' ir)
      (fun h' => separate (List.nodup_append.mp nd).2.1 h' hi))⟩
  · rintro ⟨w,p⟩
    have t := (h i).mpr ⟨w,fun e => p (.inl e)⟩
    have t' := (List.mem_append.mp t).resolve_left (fun e => p (.inr (.inl e)))
    exact (List.mem_append.mp t').resolve_left (fun e => p (.inr (.inr e)))

omit [DecidableEq V] in
theorem terminal (d : Sender F G W boundary J x)
    (cut : remainder W past J) (s : Secured W Z m past)
    (eligible : ∀ i, Z i → i ∈ W ∧ late F boundary x i)
    (allowed : Allowed G Z) (M : Match G (stays W Z) m) :
    ∀ i, Z i ↔ i = x := by
  have inc : ∀ i, stays J Z i → stays W Z i := fun i h => ⟨((cut i).mp h.1).1,h.2⟩
  apply d.br5 Z _ allowed m (restrict M inc ?_)
  · intro i hi
    obtain ⟨h,b,ord⟩ := eligible i hi
    have z := (cut i).mpr ⟨h,fun e => (s.live i e).2 hi⟩
    exact ⟨z,d.inherits i z b,ord⟩
  · intro i hi
    have h := inc i hi
    have hit := M.maps i h
    exact ⟨(cut _).mpr ⟨hit.1,unseen M s h ((cut i).mp hi.1).2⟩,hit.2⟩

theorem traverse (eq : G.edge = F.edge)
    (r : Route F G W boundary (legal F G W boundary) J v us x)
    (nd : (J ++ us).Nodup) (cut : remainder W past (J ++ us)) (s : Secured W Z m past)
    (eligible : ∀ i, Z i → i ∈ W ∧ late F boundary x i)
    (allowed : Allowed G Z) (M : Match G (stays W Z) m) :
    ∀ i, Z i ↔ i = x := by
  induction r generalizing past with
  | stop d =>
    rw [List.append_nil] at cut
    exact terminal d cut s eligible allowed M
  | @next J v p us t d e i good rest ih =>
    have member : ∀ y ∈ J, y ∈ W ∧ ¬past y :=
      fun y hy => (cut y).mp (List.mem_append.mpr (.inl hy))
    have vx := Nat.lt_of_lt_of_le e.order (increasing (path rest))
    have clean := no_loss d vx good (by intro y hy; exact (member y hy).1)
      (fun y hy => (eligible y hy).2) allowed M
    let st : Stage G W Z past := stage eq d e i (path rest)
      (fun y hy => ⟨(member _ hy).1,clean _ hy,(member _ hy).2⟩)
      (fun hv => separate nd d.member (List.mem_append.mpr
        (.inl (List.mem_append.mpr (.inl hv)))))
      (fun y hy nj np => .inl ((List.mem_append.mp ((cut y).mpr ⟨hy,np⟩)).resolve_left nj))
    have nx := (force M allowed (fun _ h => h) s st).2
    rw [cells,List.append_assoc p.i] at cut nd
    exact ih (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1 (advance nd cut) nx eligible

/-- Case 2 of Lemma 8.5, including the empty tail. The survivor order may
be a sublist of the extended order used to compute the ranks. -/
theorem br5 (eq : G.edge = F.edge)
    (r : Route F G W boundary (legal F G W boundary) J v us x)
    (route : W = J ++ us) (nd : W.Nodup) :
    Only G W x (late F boundary x) := by
  intro Z eligible allowed m M
  apply traverse (past:=fun _ => False) eq r (route ▸ nd) _ _ eligible allowed M
  · intro i
    rw [←route]
    simp
  · exact ⟨fun _ h => False.elim h,fun _ h => False.elim h⟩

theorem in_order {order : List V} (eq : G.edge = F.edge)
    (r : Route F G W boundary (legal F G W boundary) J v us x)
    (route : W = J ++ us) (nd : W.Nodup)
    (sorted : ∀ i ∈ W, boundary i → order.idxOf x ≤ order.idxOf i → F.rank x ≤ F.rank i) :
    Only G W x (fun i => boundary i ∧ order.idxOf x ≤ order.idxOf i) := by
  intro Z eligible
  apply br5 eq r route nd Z
  intro i hi
  obtain ⟨hw,hb,h⟩ := eligible _ hi
  exact ⟨hw,hb,sorted _ hw hb h⟩

#print axioms from_batches
#print axioms old_order
#print axioms path
#print axioms increasing
#print axioms forward
#print axioms exclusions
#print axioms no_loss
#print axioms separate
#print axioms advance
#print axioms terminal
#print axioms traverse
#print axioms br5
#print axioms in_order
end ParityBRSecond
