import ParityGrowthLift
import ParityRaw

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The first same-root result is not an augmenting path. Separate the
two root outlets of a source from the common-outlet case, removing
the common prefixes all the way to their last shared sender. No
assumption that both residual arms are nonempty is made here.
-/
namespace ParityGrowthFork
open Lean.Grind ParityCode ParityGuard ParityUnits ParityGrowth
  ParityPrice ParityGrowthSolve ParitySenderTrack

variable {Q : Type} {g : Frame Nat Nat Q} {b : Units g Nat}
  {x y i j k l : Nat} {xs ys : List Nat}

theorem higherThan (p : Way b i xs x) (m : k ∈ xs.map g.block) :
    b.depth (g.block i) < b.depth k := by
  induction p with
  | last => simp at m
  | next sw e _ ih =>
    have p := (b.parent _ _ sw e).2
    rw [List.map_cons,List.mem_cons] at m
    rcases m with rfl|m
    · exact p
    · exact Nat.lt_trans p (ih m)

theorem simple (p : Way b i xs x) : (xs.map g.block).Nodup := by
  induction p with
  | last => simp
  | next _ _ t ih =>
    rw [List.map_cons,List.nodup_cons]
    exact ⟨fun bad => Nat.lt_irrefl _ (higherThan t bad),ih⟩

theorem prior (p : Way b i xs x) (m : k ∈ xs.map g.block) :
    ∃ r, b.prev k = some r ∧ b.depth (g.block r) < b.depth k ∧
      ((r = i ∧ ∃ a as, xs = a::as ∧ k = g.block a) ∨ g.block r ∈ xs.map g.block) := by
  induction p with
  | last => simp at m
  | @next i j js x sw e _ ih =>
    rw [List.map_cons,List.mem_cons] at m
    rcases m with rfl|m
    · exact ⟨i,e,(b.parent _ _ sw e).2,.inl ⟨rfl,j,js,rfl,rfl⟩⟩
    · obtain ⟨r,h,d,back⟩ := ih m
      refine ⟨r,h,d,.inr ?_⟩
      rw [List.map_cons,List.mem_cons]
      exact back.imp (fun e => congrArg g.block e.1) id

theorem apart (p : Way b i xs x) (q : Way b j ys y)
    (base : g.block i = g.block j)
    (split : i = j → ∀ a as d ds, xs = a::as → ys = d::ds → g.block a ≠ g.block d)
    (l : k ∈ xs.map g.block) (r : k ∈ ys.map g.block) : False := by
  generalize h : b.depth k = n
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    obtain ⟨a,ea,lt,pa⟩ := prior p l
    obtain ⟨d,ed,_,pd⟩ := prior q r
    rw [ea] at ed
    cases ed
    rcases pa with ⟨rfl,u,us,e,z⟩|pa <;> rcases pd with ⟨e',v,vs,f,w⟩|pd
    · exact split e' u us v vs e f (z.symm.trans w)
    · have z := higherThan q pd; rw [base] at z; omega
    · have z := higherThan p pa; rw [e',←base] at z; omega
    · exact ih _ (by omega) pa pd rfl

def OnlySender (b : Units g Nat) : Prop :=
  ∀ i j, g.role i = .plus → g.role j = .plus → g.block i = g.block j →
    (∃ a, b.prev (g.block i) = some a) → i = j

/-- Retain both ordered suffixes and a proof of the actual branch
    points. This is stronger than having a shallow common ancestor. -/
structure Cut (b : Units g Nat) (x y i j : Nat) (xs ys : List Nat) : Prop where
  left : Way b i xs x
  right : Way b j ys y
  share : g.block i = g.block j
  different : i ≠ j → b.prev (g.block i) = none
  nonempty : 0 < xs.length + ys.length
  unique : ((xs++ys.reverse).map g.block).Nodup
  above : ∀ k ∈ (xs++ys.reverse).map g.block, b.depth (g.block i) < b.depth k

theorem join (p : Way b i xs x) (q : Way b j ys y) (base : g.block i = g.block j)
    (root : i ≠ j → b.prev (g.block i) = none)
    (ne : g.block x ≠ g.block y)
    (split : i = j → ∀ a as d ds, xs = a::as → ys = d::ds → g.block a ≠ g.block d) :
    Cut b x y i j xs ys := by
  refine ⟨p,q,base,root,?_,?_,?_⟩
  · cases p <;> cases q
    · contradiction
    all_goals simp <;> omega
  · rw [List.map_append,List.map_reverse,List.nodup_append]
    refine ⟨simple p,(List.reverse_perm _).nodup_iff.mpr (simple q),?_⟩
    intro k mk l ml e
    subst l
    exact apart p q base split mk (List.mem_reverse.mp ml)
  · intro k mk
    rw [List.map_append,List.map_reverse,List.mem_append,List.mem_reverse] at mk
    rcases mk with a|a
    · exact higherThan p a
    · rw [base]
      exact higherThan q a

theorem strip (one : OnlySender b) (p : Way b i xs x) (q : Way b j ys y)
    (base : g.block i = g.block j) (ne : g.block x ≠ g.block y) :
    ∃ a d us vs, Cut b x y a d us vs := by
  induction p generalizing j ys with
  | @last i si =>
    refine ⟨i,j,[],ys,join (.last si) q base ?_ ne (by simp)⟩
    intro ij
    cases e : b.prev (g.block i) with
    | none => rfl
    | some z => exact False.elim (ij (one i j si (ParitySenderTrack.start q) base ⟨z,e⟩))
  | @next i a us x sa ea p ih =>
    have si := (b.parent _ _ sa ea).1
    have stopped (neq : i ≠ j) : b.prev (g.block i) = none := by
      cases e : b.prev (g.block i) with
      | none => rfl
      | some z => exact False.elim (neq (one i j si (ParitySenderTrack.start q) base ⟨z,e⟩))
    cases q with
    | @last j sj =>
      exact ⟨i,_,_,[],join (.next sa ea p) (.last sj) base stopped ne (by simp)⟩
    | @next j d vs y sd ed q =>
      by_cases same : g.block a = g.block d
      · have ij : i = j := by rw [same,ed] at ea; exact (Option.some.inj ea).symm
        subst j
        exact ih q same ne
      · refine ⟨i,j,_,_,join (.next sa ea p) (.next sd ed q) base stopped ne ?_⟩
        intro _ c cs f fs l r
        cases l
        cases r
        exact same

variable {F P : Type} (u : Input F P) [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  (sc : Scalars P) {t : ParityInit.Table Nat F} {z : Result P}
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)

theorem only : OnlySender (ParityGrowthLift.newUnits u sc w) := by
  rintro i j si sj eq ⟨r,p⟩
  have l := ParityGrowthLift.saved u (t:=t) (z:=z) si
  have r' := ParityGrowthLift.saved u (t:=t) (z:=z) sj
  rw [l,r'] at eq
  rw [l] at p
  change i/2 = j/2 at eq
  obtain ⟨_,hn,hy,_⟩ := w.law.ok (i/2) r p
  have a := ((plus u t.B z.h z.forest i).mp si).2
  have b := ((plus u t.B z.h z.forest j).mp sj).2
  rw [←eq] at b
  have ai := (a.resolve_left (by rw [hn]; decide)).2
  have bj := (b.resolve_left (by rw [hn]; decide)).2
  omega

theorem classify (common : ParityRaw.common u z) :
    let p := ParityGrowthLift.panel u sc v w
    ∃ i j xs ys, Cut p.units z.x z.y i j xs ys ∧
      (i = j ∨ (i ≠ j ∧ i/2 = j/2 ∧ source t.B (i/2) = true)) := by
  let p := ParityGrowthLift.panel u sc v w
  have ar : ParityRaw.Arrays u z.forest p := ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  have same : root p.units z.x = root p.units z.y := by
    rw [ParityRaw.rooted ar,ParityRaw.rooted ar]
    exact common
  obtain ⟨⟨ne,sx,sy⟩,_,_⟩ := ParitySenderScan.found _ _
    (ParityExplore.dis (ParityGrowthLift.valid u sc v w)) (ParityGrowthLift.meet u sc v w)
  obtain ⟨_,l⟩ := generated p.units sx
  obtain ⟨_,r⟩ := generated p.units sy
  obtain ⟨i,j,xs,ys,cut⟩ := strip (only u sc w) l r same ne
  refine ⟨i,j,xs,ys,cut,?_⟩
  by_cases e : i=j
  · exact .inl e
  have si := ParitySenderTrack.start cut.left
  have sj := ParitySenderTrack.start cut.right
  have a := ParityGrowthLift.saved u (t:=t) (z:=z) si
  have b := ParityGrowthLift.saved u (t:=t) (z:=z) sj
  have eq := cut.share
  have no := cut.different e
  rw [a,b] at eq
  rw [a] at no
  exact .inr ⟨e,eq,((plus u t.B z.h z.forest i).mp si).2.resolve_right (fun h => h.1 no)⟩


section Split

omit [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]

theorem endpoint (p : Way b i xs x) : x = i ∨ g.block x ∈ xs.map g.block := by
  induction p with
  | last => exact .inl rfl
  | next _ _ _ ih =>
    right
    rw [List.map_cons,List.mem_cons]
    exact ih.imp (congrArg g.block) id

theorem parentOf (p : Way b i xs x) (e : b.prev (g.block x) = some y) :
    (i = x ∧ xs = []) ∨ (i = y ∧ xs = [x]) ∨ g.block y ∈ xs.map g.block := by
  induction p with
  | last => exact .inl ⟨rfl,rfl⟩
  | @next i a as x _ ea _ ih =>
    rcases ih e with ⟨rfl,rfl⟩|⟨rfl,_⟩|m
    · rw [e] at ea
      exact .inr (.inl ⟨(Option.some.inj ea).symm,rfl⟩)
    · exact .inr (.inr (List.mem_cons_self))
    · exact .inr (.inr (List.mem_cons_of_mem _ m))

theorem together (p : Way b i xs x) (q : Way b j ys y) (same : g.block i = g.block j)
    (distinct : ∀ k ∈ xs.map g.block, k ∉ ys.map g.block)
    (e : b.prev (g.block x) = some y) : i = j ∧ xs = [x] ∧ ys = [] := by
  have lt := (b.parent _ _ (ParitySenderTrack.finish p) e).2
  rcases parentOf p e with ⟨rfl,_⟩|⟨rfl,rfl⟩|m
  · have le := (higher q).1
    rw [same] at lt
    omega
  · have both := (higher q).2 (congrArg b.depth same.symm)
    exact ⟨both.2.symm,rfl,both.1⟩
  · rcases endpoint q with eq|mem
    · have lower := higherThan p m
      rw [eq,same] at lower
      omega
    · exact False.elim (distinct _ m mem)

theorem adjacent (c : Cut b x y i j xs ys) :
    (b.prev (g.block x) = some y ∨ b.prev (g.block y) = some x) ↔
      (i = j ∧ xs.length + ys.length = 1) := by
  constructor
  · intro link
    have dis := c.unique
    rw [List.map_append,List.map_reverse,List.nodup_append] at dis
    rcases link with e|e
    · obtain ⟨eq,l,r⟩ := together c.left c.right c.share
        (fun _ a b => dis.2.2 _ a _ (List.mem_reverse.mpr b) rfl) e
      simp [eq,l,r]
    · obtain ⟨eq,l,r⟩ := together c.right c.left c.share.symm
        (fun _ a b => dis.2.2 _ b _ (List.mem_reverse.mpr a) rfl) e
      simp [eq,l,r]
  · rintro ⟨rfl,n⟩
    cases c.left with
    | last =>
      cases c.right with
      | last => simp at n
      | next _ e t =>
        cases t with
        | last => exact .inr e
        | next => simp at n
    | next _ e t =>
      cases c.right with
      | last =>
        cases t with
        | last => exact .inl e
        | next => simp at n
      | next => simp at n; omega

end Split

/-- This test only reads the parent array. -/
def immediate (z : Result P) : Bool :=
  decide (z.forest.parent (z.x/2) = some z.y ∨ z.forest.parent (z.y/2) = some z.x)

theorem shape (common : ParityRaw.common u z) :
    let p := ParityGrowthLift.panel u sc v w
    ∃ i j xs ys, Cut p.units z.x z.y i j xs ys ∧
      (immediate z = true ↔ i = j ∧ xs.length + ys.length = 1) ∧
      (i = j ∨ (i ≠ j ∧ i/2 = j/2 ∧ source t.B (i/2) = true)) := by
  obtain ⟨i,j,xs,ys,cut,kind⟩ := classify u sc v w common
  refine ⟨i,j,xs,ys,cut,?_,kind⟩
  have a := adjacent cut
  have sx := ParitySenderTrack.finish cut.left
  have sy := ParitySenderTrack.finish cut.right
  have e₁ := ParityGrowthLift.saved u (t:=t) (z:=z) sx
  have e₂ := ParityGrowthLift.saved u (t:=t) (z:=z) sy
  change ((ParityGrowthLift.newUnits u sc w).prev ((ParityGrowthLift.extendFrame u t z).block z.x) = some z.y ∨
    (ParityGrowthLift.newUnits u sc w).prev ((ParityGrowthLift.extendFrame u t z).block z.y) = some z.x) ↔ _ at a
  rw [e₁,e₂] at a
  rw [immediate,decide_eq_true_eq]
  exact a

def Double (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) (i j : Nat) :=
  let gate := z.forest.gate (i/2)
  let graph := ParityPricePlain.graph u t z.h z.time
  source t.B (i/2) = false ∧ gate/2 = i/2 ∧ gate ≠ i ∧ graph.edge j i ∧ graph.edge j gate

include v w in
theorem doubleEdge (m : immediate z = true) :
    ParityRaw.common u z ∧ (Double u t z z.x z.y ∨ Double u t z z.y z.x) := by
  let p := ParityGrowthLift.panel u sc v w
  have ar : ParityRaw.Arrays u z.forest p := ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  have linked (i j : Nat) (si : p.g.role i = .plus) (sj : p.g.role j = .plus)
      (e : p.graph.edge j i) (link : z.forest.parent (i/2) = some j) :
      ParityRaw.base u z.forest i = ParityRaw.base u z.forest j ∧ Double u t z i j := by
    obtain ⟨_,src,gate,edge,_⟩ := w.law.ok _ _ link
    have ne := (((plus u t.B z.h z.forest i).mp si).2.resolve_left (by rw [src]; decide)).2
    refine ⟨?_,src,gate,Ne.symm ne,e,edge⟩
    rw [←ParityRaw.rooted ar,←ParityRaw.rooted ar]
    have pm : p.units.prev (p.g.block i) = some j := by
      change z.forest.parent ((ParityGrowthLift.extendFrame u t z).block i) = some j
      rw [ParityGrowthLift.saved u (t:=t) (z:=z) si]
      exact link
    exact (root_iff si).mp (.up pm ((root_iff sj).mpr rfl))
  obtain ⟨⟨_,sx,sy⟩,edge,_⟩ := ParitySenderScan.found _ _
    (ParityExplore.dis (ParityGrowthLift.valid u sc v w)) (ParityGrowthLift.meet u sc v w)
  rw [immediate,decide_eq_true_eq] at m
  rcases m with link|link
  · obtain ⟨a,b⟩ := linked z.x z.y sx sy (p.atlas.rev _ _ edge) link
    exact ⟨a,.inl b⟩
  · obtain ⟨a,b⟩ := linked z.y z.x sy sx edge link
    exact ⟨a.symm,.inr b⟩

#print axioms higherThan
#print axioms simple
#print axioms prior
#print axioms apart
#print axioms join
#print axioms strip
#print axioms only
#print axioms classify
#print axioms endpoint
#print axioms parentOf
#print axioms together
#print axioms adjacent
#print axioms shape
#print axioms doubleEdge
end ParityGrowthFork
