import StencilPivotFrame
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Consecutive pre-exchange row or column values are *read from the
indexed buffer* and transformed on a WHILE stream. The register 2
field word holds the saved reciprocal throughout. -/
namespace StencilPivotLane
open Lean.Grind StencilCode StencilPivotScalar StencilPivotFrame
  StencilShearScalar StencilQuiet StencilShearModel ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z : Tape F} {N w D i : Nat} {col : Bool}

def init : List Atom := [.set 24 0,.mov 26 25]
def bump : List Atom := [.inc 24,.inc 25]
def body (t : Table) (col : Bool) := (readCell t col 24 ;;ₜ write col) ;;ₜ block bump
def cmd (t : Table) (col : Bool) := block init ;;ₜ .loop 24 1 (body t col)
def bodyFee (t : Table) (w : Nat) := (2+StencilRawRead.cost t w)+3+2
def fee (t : Table) (N w : Nat) := 2+(N*(bodyFee t w+2)+1)

def value (s : Store F) (col : Bool) (x : Tape F) (j : Nat) :=
  raw col (entry s col j (x.ix 23)) (x.mem (x.ix 2))

structure State (s : Store F) (col : Bool) (x y : Tape F) (i : Nat) : Prop
    extends Kept x y (x.ix 25) (x.ix 25+i) where
  d : y.ix 22=x.ix 22
  r : y.ix 23=x.ix 23
  count : y.ix 24=i
  target : y.ix 25=x.ix 25+i
  origin : y.ix 26=x.ix 25
  data : ∀ j, j<i → y.mem (x.ix 25+j)=value s col x j

omit [DecidableEq F] in
theorem seed (s : Store F) (col : Bool) (x : Tape F) :
    State s col x (after x init) 0 := by
  refine ⟨⟨?_,fun _ _ _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,?_⟩
  · intro k h
    unfold Fixed at h
    simp [init,after,act,setI,put,show k≠24 by omega,show k≠26 by omega]
  intro j hj;omega

omit [DecidableEq F] in
theorem extend (b : Buffer t s N w D x) (hi : x.ix 2<x.ix 25)
    (p : State s col x y i) (e : Preserve y z)
    (read : z.mem 1=entry s col i (x.ix 23))
    (mem : ∀ k, 3≤k → z.mem k=y.mem k)
    {u : Tape F}
    (g : Written z u (z.ix 25) (raw col (z.mem 1) (z.mem (z.ix 2)))) :
    State s col x (after u bump) (i+1) := by
  have low := lowFront b
  have dest : z.ix 25=x.ix 25+i := (e.fixed _ (by unfold Saved;decide)).trans p.target
  have next : u.ix 25=x.ix 25+i := (g.fixed _ (by decide)).trans dest
  have idx : u.ix 24=i :=
    (g.fixed _ (by decide)).trans ((e.fixed _ (by unfold Saved;decide)).trans p.count)
  have fx (k : Nat) (h : Saved k) (safe : k≠10) (a : k≠24) (c : k≠25) :
      (after u bump).ix k=y.ix k := by
    simpa [bump,after,act,setI,put,a,c] using (g.fixed _ safe).trans (e.fixed _ h)
  refine ⟨⟨?_,?_⟩,(fx 22 (by unfold Saved;decide) (by decide) (by decide) (by decide)).trans p.d,
    (fx 23 (by unfold Saved;decide) (by decide) (by decide) (by decide)).trans p.r,
    ?_,?_,(fx 26 (by unfold Saved;decide) (by decide) (by decide) (by decide)).trans p.origin,?_⟩
  · intro k h
    have := h
    unfold Fixed at this
    exact (fx k (by unfold Saved;omega) (by omega) (by omega) (by omega)).trans (p.fixed k h)
  · intro k lo edge
    exact (g.far k lo (by omega)).trans ((mem k lo).trans (p.old k lo (by omega)))
  · simp [bump,after,act,setI,put,idx]
  · simp [bump,after,act,setI,put,next,Nat.add_assoc]
  intro j hj
  change u.mem _=_
  by_cases eij : j=i
  · subst j
    have inv : z.mem (z.ix 2)=x.mem (x.ix 2) := by
      rw [e.fixed 2 (by unfold Saved;decide),p.front,mem _ low,p.old _ low (.inl hi)]
    rw [←dest,g.value,read,inv]
    rfl
  rw [g.far _ (by omega) (by omega),mem _ (by omega),p.data _ (by omega)]

theorem run (col : Bool) (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hi : x.ix 2<x.ix 25) (hr : x.ix 23<N) :
    ∃ y, Runs (cmd t col) x y (fee t N w) ∧ State s col x y N := by
  have n := b.live.factors.dim
  obtain ⟨y,g,p⟩ := iterate (i:=24) (j:=1) (body:=body t col) (k:=bodyFee t w) (n:=N)
    (fun i y => State s col x y i) (seed s col x)
    (by
      intro i h y p
      have by' := p.toKept.live b (Nat.le_of_lt hi)
      obtain ⟨z,e,q,read,mem⟩ := StencilShearScalar.read col by' room (by decide) p.count p.r h hr
      obtain ⟨u,e',v⟩ := StencilPivotScalar.store col z
      exact ⟨by rw [p.count,by'.live.factors.dim];exact h,_,(e.seq e').seq (straight u bump),
        extend b hi p q read mem v⟩)
    (by intro y p;rw [p.count,p.fixed _ (by unfold Fixed;decide),n];exact Nat.le_refl _)
  exact ⟨y,(straight x init).seq g,p⟩

#print axioms extend
#print axioms run
end StencilPivotLane
