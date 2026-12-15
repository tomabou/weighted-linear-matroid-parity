import PortWordPass
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Selection and matching proof for a signed deterministic route.
Only the incoming word in the destination block may change. -/
namespace PortChart.Exit.Branch
open ParitySenderTrack ParitySenderPair ParityGuard ParityUnits ParityBR ParityBRUnique
open ForestLine.Executable (Cutout Fork pointOn)
variable {Q : Type} {g : Frame Nat Nat Q} {u : Units g Nat} {c : Cutout}
  {G : Graph Nat} {v w x y r i j z k : Nat} {as bs W J xs ys L H : List Nat}
  {A : Atlas u G}
open ParityGrowthFork
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000


def inletFor (g : Frame Nat Nat Q) (I : Nat→List Nat) (w : Nat)
    (L : List Nat) (z : Nat) :=
  if g.role w=.plus ∨ g.block z≠g.block w then I z else L

def yarn (g : Frame Nat Nat Q) (I J : Nat→List Nat) (w : Nat)
    (L W : List Nat) :=
  W.flatMap (fun z=>inletFor g I w L z++J z)

theorem yarn_same (A : Atlas u G) (w : Nat) (L : List Nat) (free : g.role w=.plus ∨
    g.block w∉W.map g.block) : yarn g A.I A.J w L W = tail A W := by
  induction W with
  | nil => rfl
  | cons j js ih =>
    have ok : g.role w=.plus ∨ g.block j≠g.block w := free.imp_right
      (fun off e=>off (List.mem_map.mpr ⟨j,List.mem_cons_self,e⟩))
    have rem := ih (free.imp_right (fun off m=>off (List.mem_cons_of_mem _ m)))
    unfold yarn tail at rem ⊢
    rw [List.flatMap_cons,List.flatMap_cons,rem,inletFor,if_pos ok]

theorem Twin.yarn_reverse (p : Twin u r x y (as++z::xs) ys c)
    (A : Atlas u G) (L : List Nat) (away : g.block z∉ys.map g.block)
    (eq : g.block z=g.block w) (no : g.role w≠.plus) :
    yarn g A.I A.J w L (ys++z::xs) = tail A ys++(L++arm A z xs) := by
  have nd := p.reverseSingle away
  have far : g.block w∉xs.map g.block :=
    eq ▸ (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have l := yarn_same (W:=ys) A w L (.inr (eq ▸ away))
  have r := yarn_same (W:=xs) A w L (.inr far)
  rw [yarn,List.flatMap_append,List.flatMap_cons]
  unfold yarn at l r
  rw [l,r,inletFor,if_neg (_root_.not_or.mpr ⟨no,fun ne=>ne eq⟩),List.append_assoc]
  rfl

structure SignedRequest (A : Atlas u G) (c : Cutout) (w : Nat) (L : List Nat) : Prop where
  pick : g.block w∈c.keys g.block
  sender : g.role w=.plus → Lock G (A.J w) ∧ ∀i∈A.I w,g.role i≠.plus
  single : g.role w≠.plus → g.block w=g.block c.neck → c.i=c.j
  gate : g.role w≠.plus → ∀ z,Seen u c z → g.block z=g.block w →
    Passage g G (A.J z) z w L

structure SignedWritten (A : Atlas u G) (r w : Nat) (c : Cutout) (L W : List Nat) :
    Prop extends Roll u c W where
  target : w∈yarn g A.I A.J w L W
  unique : Unique G (holes (r::yarn g A.I A.J w L W) w)

theorem Twin.issueAt (p : Twin u r x y (as++z::xs) ys c)
    (edge : G.edge x y) (other : g.block x≠g.block y) (d : Local A)
    (nest : Nest G) (req : SignedRequest A c w L) (eq : g.block z=g.block w)
    (sep : c.i=c.j → ∀ k∈(as++z::xs).map g.block, k∉ys.map g.block) :
    SignedWritten A r w c L (side g (as++z::xs) ys w) := by
  obtain ⟨l,t⟩ := stopAt (simple p.first) eq
  unfold side
  dsimp only
  rw [l,t]
  obtain ⟨⟨v,front,pr⟩,back⟩ := splitAt p.first
  have sx := finish p.first
  have sy := finish p.other
  split
  next sw =>
    obtain ⟨lock,quiet⟩ := req.sender sw
    have incoming : u.prev (g.block w)=some v := eq ▸ pr
    have upper : u.depth (g.block w)≤u.depth (g.block x) := by
      rw [←eq]
      exact (higher back).1
    have ok := forwardMatch front sw incoming d sx sy other edge upper quiet lock
    refine ⟨p.prefix sw eq,?_,?_⟩
    · rw [yarn_same A w L (.inl sw)]
      exact List.mem_flatMap.mpr ⟨w,List.mem_append_right _ List.mem_cons_self,
        List.mem_append_right _ (A.output _ sw).1⟩
    rw [yarn_same A w L (.inl sw)]
    exact ok.2
  next no =>
    have mz : z∈as++z::xs := List.mem_append_right _ List.mem_cons_self
    have inside : g.block z∈(as++z::xs).map g.block := List.mem_map_of_mem mz
    have away : g.block z∉ys.map g.block := by
      intro m
      have neck := (p.overlap _ inside m).1
      exact sep (req.single no (eq.symm.trans neck)) _ inside m
    have card := req.gate no z (p.seen mz) eq
    have ok := reverseMatch p.other back (p.reverseSingle away) (A.rev _ _ edge) d
    refine ⟨p.signedSuffix away,?_,?_⟩ <;> rw [p.yarn_reverse A L away eq no]
    · exact List.mem_append_right _ (List.mem_append_left _ card.target)
    apply card.plug d nest ok.2 (p.locked away)
    intro i
    simp only [List.mem_cons,List.mem_append]
    grind

theorem Twin.issue (p : Twin u r x y xs ys c) (m : g.block w∈xs.map g.block)
    (edge : G.edge x y) (other : g.block x≠g.block y) (d : Local A)
    (nest : Nest G) (req : SignedRequest A c w L)
    (sep : c.i=c.j → ∀ k∈xs.map g.block, k∉ys.map g.block) :
    SignedWritten A r w c L (side g xs ys w) := by
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp m
  obtain ⟨as,bs,e⟩ := List.mem_iff_append.mp hz
  subst xs
  exact p.issueAt edge other d nest req eq sep

theorem signedSelection (f : Fork u x y c) (p : c.parent g.block u.prev=some r)
    (edge : G.edge x y) (other : g.block x≠g.block y) (d : Local A)
    (nest : Nest G) (req : SignedRequest A c w L) :
    SignedWritten A r w c L (choose g c w) := by
  obtain ⟨a,b⟩ := chamber f p
  have sep : c.i=c.j → ∀ k∈(left c).map g.block, k∉(right c).map g.block := by
    intro same k l m
    rw [left,if_pos same] at l
    rw [right,if_pos same] at m
    have nd := f.unique
    rw [List.map_append,List.map_reverse,List.nodup_append] at nd
    exact nd.2.2 _ l _ (List.mem_reverse.mpr m) rfl
  unfold choose
  split
  next inside => exact a.issue inside edge other d nest req sep
  next outside =>
    have on := ((selection f).mp req.pick).resolve_left outside
    exact b.issue on (A.rev _ _ edge) other.symm d nest req (fun e k l m=>sep e k m l)

#print axioms yarn_same
#print axioms Twin.yarn_reverse
#print axioms signedSelection
end PortChart.Exit.Branch

