import ParityProgressStep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
A potential on the exposed units and the as-yet unexposed children of
old units. Fresh units cannot split during one outer period. A dormant
child carries its full budget before it is exposed, so even a high
degree expansion decreases the potential. The proofs below use the
two actual velocities of a dialed line and of an old bud.
-/
namespace ParityTermination
open Lean.Grind ParityLayout ParityBridge ParityBud ParityProjection ParityGuard
  ParityProgressRun ParityProgressEdit ParityProgressNext ParityProgressStep

/-- A line stores the physical velocity of its first endpoint. An old
normal unit stores a real representative, a bud and the inside velocity.
A wrapped source and a newly joined positive unit need only one token. -/
inductive Entry (V J : Type) where
  | line (key : J) (x y : V) (left : Role)
  | singleSource (key : J)
  | normal (key : J) (real bud : V) (inside : Role)
  | sealed (key : J)

variable {V J : Type}

def opp : Role → Role
  | .idle => .idle
  | .plus => .minus
  | .minus => .plus

def credit : Entry V J → Nat
  | .line _ _ _ .idle => 3
  | .line _ _ _ _ => 2
  | .singleSource _ => 2
  | .normal _ _ _ .idle => 3
  | .normal _ _ _ .minus => 2
  | .normal _ _ _ .plus => 1
  | .sealed _ => 1

theorem range (e : Entry V J) : 1 ≤ credit e ∧ credit e ≤ 3 := by
  cases e with
  | line _ _ _ l | normal _ _ _ l => cases l <;> simp [credit]
  | singleSource | sealed => simp [credit]

def value (a : List (Entry V J)) := (a.map credit).sum

structure Snapshot (V J : Type) where
  active : List (Entry V J)
  hidden : List (Entry V J)

def Snapshot.fuel (r : Snapshot V J) := value r.active + 3 * r.hidden.length

theorem upper (a : List (Entry V J)) : value a ≤ 3 * a.length := by
  induction a with
  | nil => simp [value]
  | cons e es ih =>
    have := (range e).2
    change value (e::es) ≤ _
    rw [show value (e::es) = credit e + value es by simp [value],List.length_cons]
    omega

theorem lower (a : List (Entry V J)) : a.length ≤ value a := by
  induction a with
  | nil => simp [value]
  | cons e es ih =>
    have := (range e).1
    rw [show value (e::es) = credit e + value es by simp [value],List.length_cons]
    omega

theorem bound (r : Snapshot V J) :
    r.fuel ≤ 3 * (r.active.length + r.hidden.length) := by
  have := upper r.active
  unfold Snapshot.fuel
  omega

def tokens (joins : List Nat) := (joins.map (fun i => max 1 (i-1))).sum

/-- Expansions remove one old root, never a fresh unit. A nontrivial
contraction can take any number ≥ 2 of exposed children. A unary
contraction is allowed only for an unwrapped original pair. -/
inductive Edit (watch : V → Role → Prop) :
    Snapshot V J → Snapshot V J → List J → List Nat → Prop where
  | shuffle {a h b k} (p : List.Perm a b) (q : List.Perm h k) :
      Edit watch ⟨a,h⟩ ⟨b,k⟩ [] []
  | line {a h j x y r r'}
      (left : r = .plus → watch x r') (right : r = .minus → watch y (opp r')) :
      Edit watch ⟨.line j x y r :: a,h⟩ ⟨.line j x y r' :: a,h⟩ [] []
  | normal {a h j x d r r'}
      (pos : r = .plus → watch x r')
      (neg : r = .minus → r' ≠ .plus → watch d (opp r')) :
      Edit watch ⟨.normal j x d r :: a,h⟩ ⟨.normal j x d r' :: a,h⟩ [] []
  | expose {a h j x d r} (kids : List (Entry V J)) :
      Edit watch ⟨.normal j x d r :: a,kids ++ h⟩ ⟨kids ++ a,h⟩ [j] []
  | wrap {a h e} (j : J)
      (leaf : (∃ i x y r, e = Entry.line i x y r) ∨ (∃ i, e = .singleSource i)) :
      Edit watch ⟨e::a,h⟩ ⟨.sealed j::a,h⟩ [] [1]
  | merge {a h} (j : J) {kids : List (Entry V J)} (many : 2 ≤ kids.length) :
      Edit watch ⟨kids ++ a,h⟩ ⟨.sealed j :: a,h⟩ [] [kids.length]
  | trans {a b c ds es us ws} (l : Edit watch a b ds us) (r : Edit watch b c es ws) :
      Edit watch a c (ds++es) (us++ws)

variable {w : V → Role → Prop} {s s' : Snapshot V J}
  {gone : List J} {added : List Nat}

theorem line_sign (force : ∀ x r, w x r → r = .plus) (x y : V) (r r' : Role)
    (l : r = .plus → w x r') (h : r = .minus → w y (opp r')) :
    r = r' ∨ r = .idle ∧ r' ≠ .idle := by
  cases r with
  | plus => exact .inl (force _ _ (l rfl)).symm
  | minus =>
    have p := force _ _ (h rfl)
    cases r' <;> simp_all [opp]
  | idle => cases r' <;> simp

theorem normal_sign (force : ∀ x r, w x r → r = .plus) (x d : V) (r r' : Role)
    (l : r = .plus → w x r') (h : r = .minus → r' ≠ .plus → w d (opp r')) :
    r = r' ∨ r = .idle ∧ r' ≠ .idle ∨ r = .minus ∧ r' = .plus := by
  cases r with
  | plus => exact .inl (force _ _ (l rfl)).symm
  | minus =>
    by_cases hp : r' = .plus
    · exact .inr (.inr ⟨rfl,hp⟩)
    have p := force _ _ (h rfl hp)
    cases r' <;> simp_all [opp]
  | idle => cases r' <;> simp

theorem sumNat {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ l r => exact l.trans r

theorem account (force : ∀ x r, w x r → r = .plus) (e : Edit w s s' gone added) :
    s'.fuel + gone.length + tokens added ≤ s.fuel ∧
    (s'.fuel = s.fuel → gone = [] ∧ added = [] ∧
      s.active.Perm s'.active ∧ s.hidden.Perm s'.hidden) := by
  induction e with
  | shuffle p q =>
    have eq := sumNat (p.map credit)
    simp [Snapshot.fuel,value,tokens,eq,q.length_eq]; exact ⟨p,q⟩
  | @line a h j x y r r' l k =>
    rcases line_sign force x y r r' l k with rfl|⟨rfl,ne⟩
    · simp [tokens]
    cases r' <;> simp [Snapshot.fuel,value,tokens,credit] at * <;> omega
  | @normal a h j x d r r' l k =>
    rcases normal_sign force x d r r' l k with rfl|⟨rfl,ne⟩|⟨rfl,rfl⟩
    · simp [tokens]
    · cases r' <;> simp [Snapshot.fuel,value,tokens,credit] at * <;> omega
    simp [Snapshot.fuel,value,tokens,credit] <;> omega
  | @expose a h j x d r kids =>
    have p := (range (.normal j x d r)).1
    have q := upper kids
    simp [Snapshot.fuel,value,tokens] at *
    omega
  | @wrap a h e j leaf =>
    have p : 2 ≤ credit e := by
      rcases leaf with ⟨i,x,y,r,rfl⟩|⟨i,rfl⟩
      · cases r <;> simp [credit]
      simp [credit]
    simp [Snapshot.fuel,value,tokens,show credit (Entry.sealed (V:=V) j) = 1 from rfl]
    omega
  | @merge a h j kids many =>
    have := lower kids
    simp [Snapshot.fuel,value,tokens,show credit (Entry.sealed (V:=V) j) = 1 from rfl] at *
    omega
  | @trans a b c ds es us ws _ _ l r =>
    have eq : tokens (us++ws) = tokens us + tokens ws := by simp [tokens]
    refine ⟨by rw [eq,List.length_append]; omega,?_⟩
    intro same
    obtain ⟨rfl,rfl,p,q⟩ := l.2 (by omega)
    obtain ⟨rfl,rfl,x,y⟩ := r.2 (by omega)
    exact ⟨rfl,rfl,p.trans x,q.trans y⟩


variable {F P K : Type} {G : Pairs V} {B : List V} {S : K → V → Bool}
  {t : K → V × V} {M C : V → V → F} {g : Frame V J P} {buds pts : List V}
  {δ : P} {caps : List P} [Field F] [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq V]

/-- The real part of the witness remains fixed, the dummy pair set does not.
The first two edits must use the actual clipped panel. The last, potentially
hypothetical, positive shift at the next closed search tests its velocity. -/
inductive Watch (G : Pairs V) (B : List V) (S : K → V → Bool) (t : K → V × V)
    (M C : V → V → F) (v : V) (r : Role) : Prop where
  | follow {graph : ParityBR.Graph V} {sup : V → V → Prop}
      (d : ParityTight.Dual graph sup K P) (same : S = d.S)
      {xs ys : List V} {ds : List K} {f : V → Bool}
      {a : V → P} {q : K → P} {ρ : Role} {es : List (Option Role)}
      {b : Board V K F P} {us zs : List K} {a' : V → P} {q' : K → P} {δ' : P}
      (shape : Segment G B f)
      (layout : (v::(xs++ys)).Perm ((ends G).filter f ++ ends (ds.map t)))
      (realize : ParityAugment.Realizes sup M xs ys) (nd : (xs++ys).Nodup)
      (unique : ParityBR.Unique graph (fun i => i ∈ xs++ys))
      (start : History G B S t v ⟨xs,ys,ds,d.cs,M,d.h,d.q⟩
        ⟨xs,ys,ds,d.cs,C,a,q⟩ [none,some ρ])
      (edits : History G B S t v ⟨xs,ys,ds,d.cs,C,a,q⟩ b es)
      (test : Shift G B S t v b us zs a' q' δ' r) :
      Watch G B S t M C v r

theorem forced (v : V) (r : Role) (h : Watch (P:=P) G B S t M C v r) : r = .plus := by
  cases h with
  | follow d eq shape layout realize nd unique start edits test =>
    subst S
    have h₀ := begin_path d layout realize nd unique
    have h₁ := (trace shape h₀ start).1
    have h₂ := (trace shape h₁ edits).1
    exact (shift shape h₂ test).2

def key : Entry V J → J
  | .line j _ _ _ | .normal j _ _ _ | .singleSource j | .sealed j => j

/-- 'view' reads the sender mask, including excluded tips. If there is
no such active unit the scan role is idle, as on padded cells. -/
def Labels (fx : Entry V J → V → Role) (s : Snapshot V J) (g : Frame V J P) :=
  ∀ x r, r ≠ .idle → (g.role x = r ↔ ∃ e ∈ s.active, key e = g.block x ∧ fx e x = r)

omit [Field F] [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] [DecidableEq V] in
theorem same_labels {h : Frame V J P} {fx : Entry V J → V → Role}
    (a : Labels fx s g) (b : Labels fx s' h) (blocks : h.block = g.block)
    (perm : s.active.Perm s'.active) : h.role = g.role := by
  funext x
  have eq (r : Role) (nr : r ≠ .idle) : g.role x = r ↔ h.role x = r := by
    rw [a _ _ nr,b _ _ nr,blocks]
    exact ⟨fun ⟨e,m,t⟩ => ⟨e,perm.mem_iff.mp m,t⟩,fun ⟨e,m,t⟩ => ⟨e,perm.mem_iff.mpr m,t⟩⟩
  by_cases p : h.role x = .idle
  · by_cases q : g.role x = .idle
    · exact p.trans q.symm
    exact (eq _ q).mp rfl
  exact ((eq _ p).mpr rfl).symm

/-- Equality-only elementary transformations expressed in the frame
of the next closed search. The donor must be an actual negative bud,
but its incoming edge is read after all previous transformations. -/
structure LocalGraft (h : Frame V J P) (buds pts : List V) (A : V → V → F)
    (e : Op V) : Prop where
  bud : e.d ∈ buds
  recv : e.y ∈ pts
  send : e.r ∈ pts
  axis : h.pos e.d = e.row
  aligned : h.pos e.d = h.pos e.y
  opp : h.pos e.d ≠ h.pos e.r
  block : h.block e.d = h.block e.y
  outward : h.block e.r ≠ h.block e.d
  rsend : h.role e.r = .plus
  ysend : h.role e.y = .plus
  down : h.role e.d = .minus
  edge : h.h e.r + h.h e.d = 0
  target : h.h e.r + h.h e.y = 0
  nz : incoming A e ≠ 0

inductive Replay (h : Frame V J P) (buds pts : List V) :
    (V → V → F) → List (Op V) → Prop where
  | empty (A) : Replay h buds pts A []
  | cons {A f fs} : LocalGraft h buds pts A f →
      Replay h buds pts (perform A f) fs → Replay h buds pts A (f::fs)

theorem convert {es : List (Op V)}
    (run : Replay (advance g δ) buds pts C es) :
    Rediscovery g buds pts δ C es := by
  induction run with
  | empty => exact .nil _
  | @cons A e _ old _ ih =>
    have p : g.role e.r = .plus := old.rsend
    have m : g.role e.d = .minus := old.down
    have y : g.role e.y = .plus := old.ysend
    have a := old.edge
    have b := old.target
    simp only [advance,p,m,y,move] at a b
    exact .cons ⟨old.bud,old.recv,old.send,old.axis,old.aligned,old.opp,old.block,
      old.outward,p,y,m,a,by grind,old.nz⟩ ih

/-- In the absence of expansions and contractions, the second snapshot
reads the same geometry. No equality of old and new labels is assumed. -/
def Unchanged (s s' : Snapshot V J) (g : Frame V J P) (buds pts : List V)
    (C : V → V → F) (δ : P) :=
  ∃ (h : Frame V J P) (fx : Entry V J → V → Role) (gs : List (Op V)),
    h.block = g.block ∧ h.pos = g.pos ∧ h.h = (advance g δ).h ∧
    Labels fx s g ∧ Labels fx s' h ∧ Replay h buds pts C gs ∧ Closed h (runAll C gs)

theorem unchanged (u : Unchanged s s' g buds pts C δ) (perm : s.active.Perm s'.active) :
    ∃ gs, Rediscovery g buds pts δ C gs ∧ Closed (advance g δ) (runAll C gs) := by
  obtain ⟨h,fx,gs,blocks,pos,price,a,b,run,closed⟩ := u
  have roles := same_labels a b blocks perm
  have eq : h = advance g δ := by
    cases h
    simp only at blocks pos price roles
    simp [advance,blocks,pos,price,roles]
  rw [eq] at run closed
  exact ⟨gs,convert run,closed⟩

variable [DecidableLE P] [DecidableEq J] [DecidableEq F] [DecidableEq P]

/-- The cap list consists of prices of exposed negative units. A zero
post-step price on any listed unit requires its removal. -/
def Step (G : Pairs V) (B : List V) (S : K → V → Bool) (t : K → V × V)
    (M : V → V → F) (g : Frame V J P) (buds pts : List V) (caps : List P)
    (δ : P) (s s' : Snapshot V J) : Prop :=
  ∃ (gone : List J) (added : List Nat) (neg : List J) (price : J → P),
    Edit (Watch (P:=P) G B S t M (clip g M buds pts (δ+δ))) s s' gone added ∧
    caps = neg.map price ∧
    (∀ j ∈ neg, ∃ x d, Entry.normal j x d .minus ∈ s.active) ∧
    (∀ j ∈ neg, price j - δ = 0 → j ∈ gone) ∧
    (gone = [] → added = [] → Unchanged s s' g buds pts (clip g M buds pts (δ+δ)) δ)

theorem decrease (st : Step G B S t M g buds pts caps δ s s')
    (change : ∀ gs, Rediscovery g buds pts δ (clip g M buds pts (δ+δ)) gs →
      Closed (advance g δ) (runAll (clip g M buds pts (δ+δ)) gs) →
      limit caps (δ+δ)) : s'.fuel < s.fuel := by
  obtain ⟨ds,as,neg,price,ed,eq,_,drop,replay⟩ := st
  obtain ⟨le,flat⟩ := account forced ed
  by_cases same : s'.fuel = s.fuel
  · obtain ⟨rfl,rfl,perm,_⟩ := flat same
    obtain ⟨gs,ok,closed⟩ := unchanged (replay rfl rfl) perm
    obtain ⟨p,mem,tie⟩ := change gs ok closed
    rw [eq] at mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    exact False.elim (List.not_mem_nil (drop _ hj (by grind)))
  omega

#print axioms range
#print axioms upper
#print axioms lower
#print axioms bound
#print axioms line_sign
#print axioms normal_sign
#print axioms sumNat
#print axioms account
#print axioms forced
#print axioms same_labels
#print axioms convert
#print axioms unchanged
#print axioms decrease
end ParityTermination
