import ParitySender

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Generate the two arms by following parent pointers, and derive all their
relevant edge exclusions. In particular no Link.pd3 or Link.pd4 is used.
-/
namespace ParitySenderTrack
open ParitySender ParityUnits ParityGuard ParityBR
variable {V K L P : Type} {g : Frame V K P} {u : Units g L}
  {G : Graph V} {s t v w x y r i j : V} {a b : K} {as bs : List V}

/-- Static data of the current units. The two prices at a tight edge
have opposite chart shifts on an output and an input, and equal chart
shifts on two outputs. All prices below use the same doubled coordinates.
Internal entries of each unit are unrestricted. -/
structure Atlas (u : Units g L) (G : Graph V) where
  J : V → List V
  I : V → List V
  gate : V → V
  rev : ∀ i j, G.edge i j → G.edge j i
  shift : Int
  tight : ∀ i j, Strong g i j → G.edge i j →
    u.value (g.h i) + u.value (g.h j) = shift
  output : ∀ v, g.role v = .plus → v ∈ J v ∧ ∀ i ∈ J v, g.block i = g.block v ∧
    ∀ j, g.block i ≠ g.block j → G.edge i j → g.role i = .plus
  input : ∀ v r, g.role v = .plus → u.prev (g.block v) = some r →
    gate v ∈ I v ∧ G.edge r (gate v) ∧
    ∀ j ∈ I v, g.block j = g.block v ∧ j ∉ J v ∧
      ∀ i, g.role i = .plus → g.block i ≠ g.block j → G.edge i j →
        ∀ p, u.unit (g.block v) = some p →
          receives u p j ∧ p.h j + u.value (g.h i) = 0
  listed : ∀ v r, g.role v = .plus → u.prev (g.block v) = some r →
    ∀ p, u.unit (g.block v) = some p → gate v = enter p

/-- No partition of the forest into trees is supplied. -/
inductive Root (u : Units g L) : K → K → Prop where
  | stop {k} (e : u.prev k = none) : Root u k k
  | up {k r z} (e : u.prev k = some r) (old : Root u (g.block r) z) : Root u k z

theorem single (h : Root u a b) {c : K} (e : Root u a c) : b = c := by
  induction h generalizing c with
  | stop eq => cases e with
    | stop => rfl
    | up h _ => simp [eq] at h
  | up eq _ ih => cases e with
    | stop h => simp [eq] at h
    | up h p => rw [eq] at h; cases h; exact ih p

inductive Way (u : Units g L) : V → List V → V → Prop where
  | last {x : V} (sx : g.role x = .plus) : Way u x [] x
  | next {v w : V} {ws : List V} {x : V} (sw : g.role w = .plus) (e : u.prev (g.block w) = some v)
      (rest : Way u w ws x) : Way u v (w::ws) x

theorem start (h : Way u v as x) : g.role v = .plus := by
  cases h with
  | last sx => exact sx
  | next sw e _ => exact (u.parent _ _ sw e).1

theorem finish (h : Way u v as x) : g.role x = .plus := by
  induction h with
  | last sx => exact sx
  | next _ _ _ ih => exact ih

theorem append (h : Way u v as x) (sw : g.role w = .plus)
    (e : u.prev (g.block w) = some x) : Way u v (as ++ [w]) w := by
  induction h with
  | last => exact .next sw e (.last sw)
  | next s l _ ih => exact .next s l (ih e)

theorem endRoot (h : Way u v as x) (o : Root u (g.block v) a) :
    Root u (g.block x) a := by
  induction h with
  | last => exact o
  | next _ e _ ih => exact ih (.up e o)

theorem higher (h : Way u v as x) :
    u.depth (g.block v) ≤ u.depth (g.block x) ∧
      (u.depth (g.block v) = u.depth (g.block x) → as = [] ∧ v = x) := by
  induction h with
  | last => exact ⟨Nat.le_refl _,fun _ => ⟨rfl,rfl⟩⟩
  | next sw e _ ih =>
    have := (u.parent _ _ sw e).2
    exact ⟨by omega, fun q => by omega⟩

/-- A linear length parent walk with a reversed accumulator.
The argument n prevents evaluating recursive calls off the forest. -/
def climb (u : Units g L) : Nat → V → List V → V × List V
  | 0, x, acc => (x,acc)
  | n+1, x, acc =>
    match u.prev (g.block x) with
    | none => (x,acc)
    | some r => climb u n r (x::acc)

def track (u : Units g L) (x : V) := climb u (u.depth (g.block x)+1) x []

theorem upwards (n : Nat) (h : Way u v as x) (d : u.depth (g.block v) < n) :
    let p := climb u n v as
    u.prev (g.block p.1) = none ∧ Way u p.1 p.2 x := by
  induction n generalizing v as with
  | zero => omega
  | succ n ih =>
    rw [climb]
    cases e : u.prev (g.block v) with
    | none => exact ⟨e,h⟩
    | some r =>
      have := (u.parent _ _ (start h) e).2
      exact ih (.next (start h) e h) (by omega)

theorem generated (u : Units g L) (sx : g.role x = .plus) :
    u.prev (g.block (track u x).1) = none ∧ Way u (track u x).1 (track u x).2 x :=
  upwards _ (.last sx) (Nat.lt_succ_self _)

variable (A : Atlas u G)

def tail (vs : List V) := vs.flatMap fun z => A.I z ++ A.J z
def arm (v : V) (vs : List V) := A.J v ++ tail A vs
def run (x : V) := arm A (track u x).1 (track u x).2
def root (u : Units g L) (x : V) := g.block (track u x).1

theorem root_iff (sx : g.role x = .plus) :
    Root u (g.block x) a ↔ root u x = a := by
  obtain ⟨done,way⟩ := generated u sx
  have tr := endRoot way (.stop done)
  exact ⟨single tr, fun e => e ▸ (show Root u (g.block x) (root u x) from tr)⟩

theorem tail_step (w : V) (as : List V) :
    tail A (w::as) = A.I w ++ arm A w as := by
  simp [tail,arm,List.append_assoc]

theorem deeper (h : Way u v as x) (hj : j ∈ tail A as) :
    u.depth (g.block v) < u.depth (g.block j) := by
  induction h with
  | last => simp [tail] at hj
  | @next v w ws x sw e _ ih =>
    have lt := (u.parent _ _ sw e).2
    rw [tail_step,arm] at hj
    rcases List.mem_append.mp hj with left|right
    · rw [((A.input w v sw e).2.2 j left).1]; exact lt
    rcases List.mem_append.mp right with front|rest
    · rw [((A.output w sw).2 j front).1]; exact lt
    exact Nat.lt_trans lt (ih rest)

theorem home (h : Way u v as x) (o : Root u (g.block v) a) (hj : j ∈ arm A v as) :
    Root u (g.block j) a := by
  induction h with
  | @last z sx =>
    have m : j ∈ A.J z := by simpa [arm,tail] using hj
    rw [((A.output _ sx).2 j m).1]; exact o
  | @next v w ws x sw e _ ih =>
    rw [arm,tail_step] at hj
    rcases List.mem_append.mp hj with left|right
    · rw [((A.output v (u.parent _ _ sw e).1).2 j left).1]; exact o
    rcases List.mem_append.mp right with front|rest
    · rw [((A.input w v sw e).2.2 j front).1]; exact .up e o
    exact ih (.up e o) rest

variable [DecidableEq K]

theorem receive (sw : g.role w = .plus) (e : u.prev (g.block w) = some v)
    (hj : j ∈ A.I w) (si : g.role i = .plus) (ne : g.block i ≠ g.block j)
    (edge : G.edge i j) : i = v ∧ j = A.gate w := by
  have h := u.ready w sw
  cases m : u.unit (g.block w) with
  | none => rw [m] at h; simp [e] at h
  | some p =>
    rw [m] at h
    have pp := u.parent _ _ sw e
    have he : p.h (enter p) + u.value (g.h v) = 0 := by
      simpa [base,e] using h.2.2
    have gate : p.forward = false → p.ports p.gate := by
      intro fw
      have s := h.1
      simp [Sends,fw] at s
      exact s.2
    obtain ⟨hz,tight⟩ := ((A.input w v sw e).2.2 j hj).2.2 i si ne edge p m
    rw [A.listed _ _ sw e _ m]
    exact entrance u m pp.1 pp.2 gate he si hz tight

/-- For an edge entering the remaining arm from a sender, either the
target itself sends, or the origin is an actual parent on this arm. -/
theorem target (h : Way u v as x) (o : Root u (g.block v) a)
    (hj : j ∈ tail A as) (si : g.role i = .plus) (ne : g.block i ≠ g.block j)
    (edge : G.edge i j) :
    g.role j = .plus ∨
    (Root u (g.block i) a ∧ u.depth (g.block v) ≤ u.depth (g.block i) ∧
      (u.depth (g.block v) = u.depth (g.block i) →
        i = v ∧ ∃ w ws, as = w::ws ∧ j = A.gate w)) := by
  induction h with
  | last => simp [tail] at hj
  | @next v w ws x sw e _ ih =>
    rw [tail_step,arm] at hj
    rcases List.mem_append.mp hj with entry|after
    · obtain ⟨rfl,eq⟩ := receive A sw e entry si ne edge
      exact .inr ⟨o,Nat.le_refl _,fun _ => ⟨rfl,w,ws,rfl,eq⟩⟩
    rcases List.mem_append.mp after with exit|rest
    · exact .inl (((A.output w sw).2 j exit).2 i ne.symm (A.rev _ _ edge))
    rcases ih (.up e o) rest with send|⟨ha,d,_⟩
    · exact .inl send
    have := (u.parent _ _ sw e).2
    exact .inr ⟨ha,by omega,by intro; omega⟩

include A in
theorem collision (si : g.role i = .plus) (sj : g.role j = .plus)
    (sx : g.role x = .plus) (sy : g.role y = .plus)
    (ne : g.block i ≠ g.block j) (other : g.block x ≠ g.block y)
    (edge : G.edge i j) (fixed : G.edge x y) :
    (i = x ∧ j = y) ∨ (i = y ∧ j = x) :=
  sidon (forest u) si sj sx sy ne other
    ((A.tight i j ⟨ne,si,sj⟩ edge).trans (A.tight x y ⟨other,sx,sy⟩ fixed).symm)

omit [DecidableEq K] in
theorem away (h : Root u (g.block i) a) (k : Root u (g.block j) b)
    (diff : a ≠ b) : g.block i ≠ g.block j :=
  fun eq => diff (single (eq ▸ h) k)

/-- The front output can leave only via its designated port.
If the arm continues, the mate is the following gate.
If the arm ends, the mate is the other terminal. -/
theorem first (l : Way u v as x) (r : Way u w bs y)
    (o : Root u (g.block v) a) (p : Root u (g.block w) b) (diff : a ≠ b)
    (fixed : G.edge x y) (hi : i ∈ A.J v)
    (hj : j ∈ tail A as ∨ j ∈ arm A w bs) (edge : G.edge i j) :
    i = v ∧ ((as = [] ∧ j = y) ∨ ∃ z zs, as = z::zs ∧ j = A.gate z) := by
  obtain ⟨bi,send⟩ := (A.output v (start l)).2 i hi
  have ri : Root u (g.block i) a := bi.symm ▸ o
  have rx := endRoot l o
  have ry := endRoot r p
  have other := away rx ry diff
  rcases hj with lt|rt
  · have deeperJ := deeper A l lt
    have ne : g.block i ≠ g.block j := by rw [bi]; intro eq; rw [eq] at deeperJ; omega
    have si := send _ ne edge
    rcases target A l o lt si ne edge with sj|⟨_,_,h⟩
    · have rj := home A l o (List.mem_append.mpr (.inr lt))
      rcases collision A si sj (finish l) (finish r) ne other edge fixed with h|h
      · exact False.elim (away rj ry diff (congrArg g.block h.2))
      · exact False.elim (away ri ry diff (congrArg g.block h.1))
    obtain ⟨he,t⟩ := h (by rw [bi])
    exact ⟨he,.inr t⟩
  · have rj := home A r p rt
    have ne := away ri rj diff
    have si := send _ ne edge
    have sj : g.role j = .plus := by
      rcases List.mem_append.mp rt with m|m
      · exact ((A.output w (start r)).2 j m).2 i ne.symm (A.rev _ _ edge)
      rcases target A r p m si ne edge with s|h
      · exact s
      · exact False.elim (diff (single ri h.1))
    rcases collision A si sj (finish l) (finish r) ne other edge fixed with h|h
    · obtain ⟨nil,e⟩ := (higher l).2 (by rw [←bi,h.1])
      exact ⟨h.1.trans e.symm,.inl ⟨nil,h.2⟩⟩
    · exact False.elim (away ri ry diff (congrArg g.block h.1))

#print axioms single
#print axioms start
#print axioms finish
#print axioms append
#print axioms endRoot
#print axioms higher
#print axioms upwards
#print axioms generated
#print axioms root_iff
#print axioms tail_step
#print axioms deeper
#print axioms home
#print axioms receive
#print axioms target
#print axioms collision
#print axioms away
#print axioms first
end ParitySenderTrack
