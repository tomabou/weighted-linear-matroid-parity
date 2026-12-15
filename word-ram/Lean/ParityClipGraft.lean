import ParityClip
import ParityTermination

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Serialisation of whole equality-only repair operations. The chosen
bud may be either a row or a column. Each batch reads its own current
matrix, and may include off-axis and invisible zero coefficients. -/
namespace ParityClipGraft
open Lean.Grind ParityLayout ParityBud ParityProjection ParityGuard
  ParityProgressWitness ParityShieldPort ParityProgressNext ParityProgressStep
  ParityTermination

variable {V K F P J : Type} {C A D : V → V → F} {d r y : V}
  {S : K → V → Bool} {q : K → P} {cs : List K} {a : V → P}
  {h g : Frame V J P} {buds pts : List V} {b : Bool}
  [Field F] [IntModule P]

/-- A row-donor panel, read in transposed coordinates. -/
def side (b : Bool) (C : V → V → F) := if b then turn C else C

omit [Field F] in
theorem double (b : Bool) (C : V → V → F) : side b (side b C) = C := by
  cases b <;> rfl

def Front (g : Frame V J P) (pts : List V) (C : V → V → F) :=
  ∀ i j, C i j ≠ 0 → g.pos i = true ∧ g.pos j = false ∧
    (Outside g i j → i ∈ pts ∧ j ∈ pts)

omit [IntModule P] in
theorem read (hz : Front g pts C) (b : Bool) (i j : V) (nz : side b C i j ≠ 0) :
    g.pos i ≠ b ∧ g.pos j = b ∧ (Outside g i j → i ∈ pts ∧ j ∈ pts) := by
  cases b with
  | false =>
    obtain ⟨p,t,x⟩ := hz i j nz
    exact ⟨by simp [p],t,x⟩
  | true =>
    obtain ⟨p,t,x⟩ := hz j i nz
    exact ⟨by simp [t],p,fun o => (x (Ne.symm o)).symm⟩

variable [DecidableEq V]
omit [IntModule P] in
theorem transfer {e : Op V} (hz : Front g pts C)
    (align : g.pos e.d = g.pos e.y)
    (toPoint : e.y ∈ pts) (same : g.block e.d = g.block e.y) :
    Front g pts (perform C e) := by
  intro i j nz
  by_cases eq : perform C e i j = C i j
  · exact hz _ _ (eq ▸ nz)
  cases w : e.row <;> simp only [perform,w,Bool.false_eq_true,↓reduceIte] at eq
  · obtain ⟨hy,hd⟩ := donor _ _ eq
    subst j
    obtain ⟨p,t,x⟩ := hz _ _ hd
    exact ⟨p,align.symm.trans t,fun o =>
      ⟨(x (by unfold Outside at *; grind)).1,toPoint⟩⟩
  · obtain ⟨hy,hd⟩ := donor (i:=j) (j:=i) (turn C) e eq
    subst i
    obtain ⟨p,t,x⟩ := hz e.d j hd
    exact ⟨align.symm.trans p,t,fun o =>
      ⟨toPoint,(x (by unfold Outside at *; grind)).2⟩⟩

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] [DecidableLE P] [DecidableEq J] [DecidableEq F] [DecidableEq P] in
omit [OrderedAdd P] in
theorem clipped (hz : Front g pts C) (buds : List V) (x : P) :
    Front g pts (clip g C buds pts x) := by
  have all : ∀ e ∈ ops g C buds pts, ParityClip.Plan g buds pts e :=
    fun _ m => ParityClip.plan m
  unfold ParityProgressStep.clip
  generalize ops g C buds pts = es at all ⊢
  induction es generalizing C with
  | nil => exact hz
  | cons e es ih =>
    rw [trial]
    split
    · have h := all _ List.mem_cons_self
      exact ih (transfer hz h.same h.recv h.block)
        (fun _ m => all _ (List.mem_cons_of_mem _ m))
    exact hz

/-- Height need only agree with the cut prices on exposed, scanned
points. No such condition is imposed on the hidden tip. -/
structure Prices (h : Frame V J P) (pts : List V)
    (S : K → V → Bool) (cs : List K) (a : V → P) (q : K → P) : Prop where
  heightEq : ∀ x ∈ pts, h.h x = height S cs a q x
  disjoint : ∀ i ∈ pts, ∀ j ∈ pts, Outside h i j →
    ∀ k ∈ cs, S k i = true → S k j = false

omit [DecidableEq V] in
theorem zero (p : Prices h pts S cs a q) (hr : r ∈ pts) (hy : y ∈ pts)
    (out : Outside h r y) (tie : sep S q cs r y = a r + a y) :
    h.h r + h.h y = 0 := by
  rw [p.heightEq r hr,p.heightEq y hy]
  rw [separate (p.disjoint r hr y hy out)] at tie
  unfold height
  grind

/-- Properties of the sending parent and its positive child in the final
forest. The designated child is a Boolean mask over *all* vertices. -/
structure Task (h : Frame V J P) (buds pts : List V) (Q : V → V → P) (a : V → P)
    (C : V → V → F) (d r : V) (H : V → Bool) : Prop where
  bud : d ∈ buds
  out : Outside h r d
  minus : h.role d = .minus
  plus : h.role r = .plus
  owned : ∀ y, H y = true → h.block d = h.block y
  send : ∀ y ∈ pts, H y = true → h.role y = .plus
  pivot : side (h.pos d) C r d ≠ 0
  tie : Q r d = a r + a d

def patch (b : Bool) (d r : V) (mask : V → Bool) (C : V → V → F) :=
  side b (repair (side b C) r d mask)

variable {H mask : V → Bool}

omit [DecidableEq V] in
theorem local_op (p : Prices h pts S cs a q) (hz : Front h pts C)
    (z : Task h buds pts (sep S q cs) a C d r H)
    (member : H y = true) (eq : sep S q cs r y = a r + a y)
    (nz : side (h.pos d) C r y ≠ 0) :
    LocalGraft h buds pts C ⟨h.pos d,d,y,r⟩ := by
  obtain ⟨opp,_,din⟩ := read hz _ _ _ z.pivot
  obtain ⟨hr,hd⟩ := din z.out
  obtain ⟨_,align,yin⟩ := read hz _ _ _ nz
  have out : Outside h r y := by
    unfold Outside
    rw [← z.owned _ member]
    exact z.out
  have hy := (yin out).2
  refine ⟨z.bud,hy,hr,rfl,align.symm,Ne.symm opp,z.owned _ member,z.out,z.plus,
    z.send _ hy member,z.minus,zero p hr hd z.out z.tie,zero p hr hy out eq,?_⟩
  have v := z.pivot
  cases w : h.pos d <;> simp [incoming,side,turn,w] at v ⊢ <;> exact v

omit [IntModule P] in
theorem side_write (b : Bool) (C : V → V → F) (d r y i j : V) :
    side b (perform C ⟨b,d,y,r⟩) i j =
      if j = y then schur (side b C) r d i j else side b C i j := by
  cases b <;> simp [side,perform,col,turn,schur] <;> grind

omit [Field F] [IntModule P] [DecidableEq V] in
theorem incoming_side (b : Bool) (C : V → V → F) (d r y : V) :
    incoming C ⟨b,d,y,r⟩ = side b C r d := by
  cases b <;> rfl

theorem keep_front {es : List (Op V)} (hz : Front h pts C)
    (h1 : Replay h buds pts C es) : Front h pts (runAll C es) := by
  induction h1 with
  | empty => exact hz
  | cons pre _ ih => exact ih (transfer hz pre.aligned pre.recv pre.block)

theorem serialize (ys : List V)
    (valid : ∀ y ∈ ys, LocalGraft h buds pts C ⟨b,d,y,r⟩) :
    ∃ gs, Replay h buds pts C gs ∧
      ∀ i j, side b (runAll C gs) i j =
        if j ∈ ys then schur (side b C) r d i j else side b C i j := by
  induction ys generalizing C with
  | nil => exact ⟨[],.empty _,fun _ _ => by simp [runAll]⟩
  | cons y ys ih =>
    have tail : ∀ x ∈ ys, LocalGraft h buds pts C ⟨b,d,x,r⟩ :=
      fun _ m => valid _ (List.mem_cons_of_mem _ m)
    by_cases skip : y ∈ ys
    · obtain ⟨gs,replay,w⟩ := ih tail
      refine ⟨gs,replay,?_⟩
      intro i j
      have iff : j ∈ y::ys ↔ j ∈ ys := by simp; grind
      simp only [iff,w]
    have head := valid y List.mem_cons_self
    have dy : d ≠ y := fun e => by
      have neg : h.role d = .minus := head.down
      have pos : h.role y = .plus := head.ysend
      grind
    let C' := perform C ⟨b,d,y,r⟩
    have stable : ∀ i, side b C' i d = side b C i d :=
      fun i => (side_write _ _ _ _ _ _ _).trans (if_neg dy)
    have tail' : ∀ x ∈ ys, LocalGraft h buds pts C' ⟨b,d,x,r⟩ := by
      intro x m
      have same := tail x m
      refine {same with nz := ?_}
      rw [incoming_side,stable,← incoming_side b C d r x]
      exact same.nz
    obtain ⟨gs,replay,w⟩ := ih tail'
    refine ⟨⟨b,d,y,r⟩::gs,.cons head replay,?_⟩
    intro i j
    change side b (runAll C' gs) i j = _
    rw [w]
    by_cases old : j ∈ ys
    · have ne : j ≠ y := by grind
      rw [if_pos old,if_pos (List.mem_cons_of_mem _ old)]
      unfold schur
      rw [stable,stable]
      simp only [C',side_write,if_neg ne]
    · rw [if_neg old]
      simp only [List.mem_cons,old,or_false,C',side_write]

variable [DecidableEq F] [DecidableEq P]
open ParityInsert in
def targets (pts : List V) (mask : V → Bool) (A : V → V → F) (r : V) :=
  pts.filter fun y => mask y && decide (A r y ≠ 0)

open ParityInsert in
theorem batch (p : Prices h pts S cs a q) (hz : Front h pts C)
    (z : Task h buds pts (sep S q cs) a C d r H) :
    ∃ gs, Replay h buds pts C gs ∧ runAll C gs =
      patch (h.pos d) d r (maskEq H (sep S q cs) a r) C := by
  let b := h.pos d
  let m := maskEq H (sep S q cs) a r
  let T := targets pts m (side b C) r
  have valid : ∀ y ∈ T, LocalGraft h buds pts C ⟨b,d,y,r⟩ := by
    intro y mem
    simp only [T,targets,List.mem_filter,m,maskEq,Bool.and_eq_true,decide_eq_true_eq] at mem
    exact local_op p hz z mem.2.1.1 mem.2.1.2 mem.2.2
  obtain ⟨gs,replay,eq⟩ := serialize T valid
  refine ⟨gs,replay,?_⟩
  have same : side b (runAll C gs) = repair (side b C) r d m := by
    funext i j
    rw [eq,repair]
    simp only [T,targets,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    cases ok : m j with
    | false => simp
    | true =>
      by_cases nz : side b C r j ≠ 0
      · have own := z.owned j (Bool.and_eq_true _ _ |>.mp ok).1
        have out : Outside h r j := by
          unfold Outside
          rw [←own]
          exact z.out
        have mem := ((read hz b r j nz).2.2 out).2
        simp [mem,nz]
      · have eq0 : side b C r j = 0 := by grind
        simp [eq0,schur,Field.div_eq_mul_inv]
        grind
  exact (double b _).symm.trans (congrArg (side b) same)

/-- Actual simultaneous repair batches. No edge entries of subsequent
panels are assumed to agree with those of earlier panels. -/
inductive Batches (h : Frame V J P) (buds pts : List V) (Q : V → V → P) (a : V → P) :
    (V → V → F) → (V → V → F) → Prop where
  | nil (A : V → V → F) : Batches h buds pts Q a A A
  | next {A D : V → V → F} {d r : V} {H : V → Bool} (job : Task h buds pts Q a A d r H)
      (tail : Batches h buds pts Q a
        (patch (h.pos d) d r (ParityInsert.maskEq H Q a r) A) D) :
      Batches h buds pts Q a A D

omit [DecidableEq F] [DecidableEq P] in
theorem concatenate {gs es : List (Op V)}
    (fst : Replay h buds pts C gs) (snd : Replay h buds pts (runAll C gs) es) :
    Replay h buds pts C (gs++es) := by
  induction fst with
  | empty => exact snd
  | cons j _ ih => exact .cons j (ih snd)

theorem replay (p : Prices h pts S cs a q) (hz : Front h pts C)
    (run : Batches h buds pts (sep S q cs) a C D) :
    ∃ gs, Replay h buds pts C gs ∧ runAll C gs = D := by
  induction run with
  | nil => exact ⟨[],.empty _,rfl⟩
  | next job _ ih =>
    obtain ⟨gs,first,eq⟩ := batch p hz job
    obtain ⟨es,last,r⟩ := ih (eq ▸ keep_front hz first)
    refine ⟨gs++es,concatenate first (eq.symm ▸ last),?_⟩
    unfold runAll at eq
    rw [runAll,List.foldl_append,eq]
    exact r

variable {s s' : Snapshot V J} {fx : ParityTermination.Entry V J → V → Role}
  {δ : P}

/-- Changes of the sender labels between searches are allowed. The
height equation and exposed labels concern the second search. -/
theorem unchanged (p : Prices h pts S cs a q) (hz : Front h pts C)
    (run : Batches h buds pts (sep S q cs) a C D)
    (blocks : h.block = g.block) (pos : h.pos = g.pos)
    (price : h.h = (advance g δ).h)
    (before : Labels fx s g) (after : Labels fx s' h)
    (done : Closed h D) :
    Unchanged s s' g buds pts C δ := by
  obtain ⟨gs,x,e⟩ := replay p hz run
  exact ⟨h,fx,gs,blocks,pos,price,before,after,x,e.symm ▸ done⟩

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [DecidableLE P] [DecidableEq J]

/-- Direct construction of the stable case of the termination argument.
The initial exposed support is all that needs checking for all batches. -/
theorem from_clip (p : Prices h pts S cs a q) (hz : Front g pts C)
    (run : Batches h buds pts (sep S q cs) a (clip g C buds pts (δ+δ)) D)
    (blocks : h.block = g.block) (pos : h.pos = g.pos)
    (price : h.h = (advance g δ).h)
    (before : Labels fx s g) (after : Labels fx s' h)
    (done : Closed h D) :
    Unchanged s s' g buds pts (clip g C buds pts (δ+δ)) δ := by
  have old := clipped hz buds (δ+δ)
  have new : Front h pts (clip g C buds pts (δ+δ)) := by
    unfold Front Outside
    rw [blocks,pos]
    exact old
  exact unchanged p new run blocks pos price before after done

#print axioms double
#print axioms read
#print axioms transfer
#print axioms clipped
#print axioms zero
#print axioms local_op
#print axioms side_write
#print axioms incoming_side
#print axioms keep_front
#print axioms serialize
#print axioms batch
#print axioms concatenate
#print axioms replay
#print axioms unchanged
#print axioms from_clip
end ParityClipGraft
