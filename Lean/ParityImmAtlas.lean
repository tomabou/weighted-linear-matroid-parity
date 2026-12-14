import ParityImmPath
import ParityImmEdges

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Replacing one ordinary child of the real-line sender forest by
its immediate contraction. The only visible output remains its mate. -/
namespace ImmAtlas
open ParityCode ParityGuard ParityBR ParityGrowth ParityCollision ParityBud
  ParityUnits ParitySenderPair ParitySenderTrack ParitySenderCuts ParitySenderReal

variable {F P Q : Type} {u : Input F P} {B : List Nat} {h : Nat → Q}
  {G H : Graph Nat} {s : State} {r g a t d i x : Nat} {f : Frame Nat Nat Q}
  {U : Units f Nat} {c : Chart u B h G}

def input (s : State) (g d k : Nat) := if k=g/2 then d else s.gate k
def output (t g a x : Nat) := if x=a then [t,g,a] else [x]

structure Patch (c : Chart u B h G) (s : State) (H : Graph Nat)
    (r g a t d : Nat) (U : Units f Nat) : Prop where
  law : Law u B h G s
  edit : ImmEdges.Edit G.edge H.edge r g a t d
  paths : ImmPath.Paths H t d g a
  freeT : t ∉ ends (lines u)
  freeD : d ∉ ends (lines u)
  group : g/2 = a/2
  child : s.parent (g/2) = some r
  gate : s.gate (g/2) = g
  leaf : ∀ k, s.parent k ≠ some a ∧ s.parent k ≠ some g
  role : ∀ x, f.role x = .plus ↔ (frame u B h s).role x = .plus
  block : ∀ x ∈ ends (lines u), f.block x = x/2
  tip : f.block t = g/2
  bud : f.block d = g/2
  height : ∀ x ∈ ends (lines u), f.h x = h x
  confined : ∀ p, H.pos p → ∃ k, source B k = true ∧ ∀ i, p i → f.block i = k
  prev : U.prev = s.parent
  value : U.value = c.value
  inlet : ∀ k y, s.parent k = some y → ∀ p, U.unit k = some p →
    input s g d k = enter p ∧ ParitySender.receives U p (input s g d k) ∧
      p.h (input s g d k) = c.value (h (s.gate k)) - c.shift

variable (b : Patch c s H r g a t d U)
include b
theorem live (sx : f.role x = .plus) : x ∈ ends (lines u) :=
  ParityGrowth.live u B h s x ((b.role x).mp sx)

theorem old (m : i ∈ ends (lines u)) : i ≠ t ∧ i ≠ d :=
  ⟨fun e => b.freeT (e ▸ m),fun e => b.freeD (e ▸ m)⟩

theorem key (sx : f.role x = .plus) : x/2 = g/2 ↔ x = a := by
  refine ⟨?_,fun e => by rw [e,b.group]⟩
  intro eq
  have v := (ParityGrowth.plus u B h s x).mp ((b.role x).mp sx)
  have sn := (b.law.ok _ _ b.child).2.1
  rw [eq,sn,b.gate] at v
  have n := (b.paths.out.nd)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
  have q : x ≠ g := (v.2.resolve_left (by decide)).2
  have := b.group
  omega

theorem cast (sx : f.role x = .plus) :
    f.block x = x/2 ∧ U.value (f.h x) = c.value (h x) := by
  have m := live b sx
  rw [b.block _ m,b.height _ m,b.value]
  exact ⟨rfl,rfl⟩

theorem passive (sx : f.role x = .plus) (j : Nat) (m : j ∈ output t g a x) :
    f.block j = f.block x ∧ ∀ y, f.block j ≠ f.block y → H.edge j y → f.role j = .plus := by
  by_cases e : x = a
  · subst x
    have ba := (cast b sx).1.trans b.group.symm
    have gm : g ∈ ends (lines u) := (live_iff _ _).mpr (b.group.symm ▸ (live_iff _ _).mp (live b sx))
    have bg := b.block g gm
    have bt := b.tip
    have bd := b.bud
    simp only [output,if_true,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · refine ⟨bt.trans ba.symm,?_⟩
      intro y ne ed
      have := (b.edit.tip y).mp ed
      grind only
    · refine ⟨bg.trans ba.symm,?_⟩
      intro y ne ed
      have := (b.edit.gate y).mp ed
      grind only
    exact ⟨rfl,fun _ _ _ => sx⟩
  have eq := List.mem_singleton.mp (show j ∈ [x] by simpa [output,e] using m)
  subst j
  exact ⟨rfl,fun _ _ _ => sx⟩

theorem receives {k y : Nat} (pr : s.parent k = some y) :
    H.edge y (input s g d k) ∧ f.block (input s g d k) = k ∧
    ∀ i, f.role i = .plus → H.edge i (input s g d k) → G.edge i (s.gate k) := by
  obtain ⟨hk,_,gate,link,sy,_⟩ := b.law.ok _ _ pr
  by_cases eq : k = g/2
  · subst k
    have yr := Option.some.inj (pr.symm.trans b.child)
    subst y
    rw [input,if_pos rfl,b.gate]
    refine ⟨b.edit.rd,b.bud,?_⟩
    intro i si
    have ⟨l,h⟩ := old b (live b si)
    exact (b.edit.copy _ l h).mp
  have m := (live_iff u (s.gate k)).mpr (gate.symm ▸ hk)
  obtain ⟨l,hd⟩ := old b m
  have sub : s.gate k ∉ [d,t,g,a] := by
    have := b.group
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    grind only
  have out : y ∉ [d,t,g,a] := by
    have ⟨q,w⟩ := old b (ParityGrowth.live u B h _ _ sy)
    have j := b.leaf k
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    grind only
  rw [input,if_neg eq]
  refine ⟨(b.edit.plain _ _ out sub).mpr link,(b.block _ m).trans gate,?_⟩
  intro i si
  have ⟨q,w⟩ := old b (live b si)
  exact b.edit.real _ _ q w l hd

theorem separated {y : Nat} (sx : f.role x = .plus) (pr : s.parent (x/2) = some y) :
    input s g d (x/2) ∉ output t g a x := by
  by_cases eq : x=a
  · subst x
    rw [output,if_pos rfl,input,if_pos b.group.symm]
    exact (List.nodup_cons.mp b.paths.nd).1
  rw [output,if_neg eq,input,if_neg (mt (key b sx).mp eq)]
  have v := (ParityGrowth.plus u B h s x).mp ((b.role x).mp sx)
  have sn := (b.law.ok _ _ pr).2.1
  exact fun e => (v.2.resolve_left (by rw [sn]; decide)).2 (List.mem_singleton.mp e).symm

def atlas (b : Patch c s H r g a t d U) : Atlas U H where
  J := output t g a
  I x := [input s g d (x/2)]
  gate x := input s g d (x/2)
  rev := b.edit.rev
  shift := c.shift
  tight := by
    intro i j v e
    have ⟨bi,vi⟩ := cast b v.2.1
    have ⟨bj,vj⟩ := cast b v.2.2
    have ⟨i₁,i₂⟩ := old b (live b v.2.1)
    have ⟨j₁,j₂⟩ := old b (live b v.2.2)
    rw [vi,vj]
    exact c.paired i j (by rw [←bi,←bj]; exact v.1) (b.edit.real _ _ i₁ i₂ j₁ j₂ e)
  output := by
    intro x sx
    exact ⟨by by_cases h : x = a <;> simp [ImmAtlas.output,h],passive b sx⟩
  input := by
    intro x y sx pr
    have bx := (cast b sx).1
    rw [b.prev,bx] at pr
    obtain ⟨ed,eq,covered⟩ := receives b pr
    refine ⟨List.mem_cons_self,ed,?_⟩
    intro j hj
    obtain rfl := List.mem_singleton.mp hj
    refine ⟨eq.trans bx.symm,separated b sx pr,?_⟩
    intro i si ne e p ep
    rw [bx] at ep
    obtain ⟨_,rec,val⟩ := b.inlet _ _ pr p ep
    refine ⟨rec,?_⟩
    have bi := (cast b si).1
    have dec := (b.law.ok _ _ pr).2.2.1
    have prc := c.paired _ _ (by rw [dec,←bi,←eq]; exact ne) (covered _ si e)
    rw [val,(cast b si).2]
    omega
  listed := by
    intro x y sx pr p ep
    rw [b.prev,(cast b sx).1] at pr
    rw [(cast b sx).1] at ep
    exact (b.inlet _ _ pr p ep).1


theorem localPorts : Local (atlas b) := by
  constructor
  · intro p hp i j hi hj
    obtain ⟨_,_,loc⟩ := b.confined p hp
    exact (loc _ hi).trans (loc _ hj).symm
  · intro x _
    change Port H (output t g a x) (output t g a x) x
    by_cases e : x=a
    · subst x
      rw [output,if_pos rfl]
      exact b.paths.out
    rw [output,if_neg e]
    exact onePort [x] x List.mem_cons_self (fun _ _ _ _ hi _ => List.mem_singleton.mp hi)
  · intro x y sx pr
    change Port H ([input s g d (x/2)] ++ output t g a x) [input s g d (x/2)]
      (input s g d (x/2)) ∧ OneCut H ([input s g d (x/2)] ++ output t g a x) _
    rw [b.prev,(cast b sx).1] at pr
    change _ ∧ OneCut H _ [input s g d (x/2)]
    by_cases e : x=a
    · subst x
      rw [output,if_pos rfl,input,if_pos b.group.symm]
      exact b.paths.ins
    rw [output,if_neg e]
    refine ⟨onePort _ _ List.mem_cons_self ?_,.inl
      (fun _ _ i j => (List.mem_singleton.mp i).trans (List.mem_singleton.mp j).symm)⟩
    intro p hp m
    obtain ⟨k,hk,loc⟩ := b.confined p hp
    have q := ((receives b pr).2.1.symm.trans (loc _ m))
    have sn := (b.law.ok _ _ pr).2.1
    rw [←q,sn] at hk
    contradiction

theorem marks : Marks (atlas b) := by
  constructor
  · intro q pos x _
    change Odd q (output t g a x)
    by_cases e : x=a
    · rw [output,if_pos e]
      exact (b.paths.marks q pos).1
    rw [output,if_neg e]
    exact oddOne q x
  exact fun q _ x _ _ _ => oddOne q (input s g d (x/2))

theorem real : Real (atlas b) B (lines u) := by
  refine ⟨nd_lines (ParityPad.nd u),?_,?_,?_⟩
  · intro e he
    rw [b.block _ (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩),
      b.block _ (ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩)]
    rw [padded] at he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
    change 2*k/2 = (2*k+1)/2
    omega
  · intro x sx e
    rw [b.prev,(cast b sx).1] at e
    have old := (ParityGrowth.real c b.law).rootLine x ((b.role x).mp sx) e
    have ne : x ≠ a := by
      intro eq
      rw [(key b sx).mpr eq,b.child] at e
      contradiction
    change ∃ i ∈ lines u, ParityDefect.single B i = true ∧
      ∀ j ∈ lines u, ParityDefect.single (output t g a x) j = true ↔ j = i
    rw [output,if_neg ne]
    exact old
  · intro x y sx e
    rw [b.prev,(cast b sx).1] at e
    change ∀ j ∈ lines u,
      j.1 ∈ [input s g d (x/2)] ++ output t g a x ↔
      j.2 ∈ [input s g d (x/2)] ++ output t g a x
    by_cases eq : x=a
    · subst x
      rw [output,if_pos rfl,input,if_pos b.group.symm]
      have z := ImmPath.real (u:=u) (x:=a) b.paths b.group (.inr rfl) b.freeT b.freeD
      rw [ImmPath.route,if_pos rfl] at z
      exact z
    rw [output,if_neg eq,input,if_neg (mt (key b sx).mp eq)]
    exact (ParityGrowth.real c b.law).full x y ((b.role x).mp sx) e

#print axioms live
#print axioms old
#print axioms key
#print axioms cast
#print axioms passive
#print axioms receives
#print axioms separated
#print axioms localPorts
#print axioms marks
#print axioms real
end ImmAtlas
