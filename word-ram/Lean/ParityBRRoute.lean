import ParityBRLine
import ParityBRSecond

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# BR4 and BR5 on one and the same forward decomposition
The child routing dictionary certifies unique matchings with one deleted
port. The receiver's single-loss rule suffices for all its exit sets.
-/
namespace ParityBRRoute
open ParityBR ParityBRChain ParityBRUnique ParityBRPath ParityPD ParityBRSecond
variable {V : Type} {G : Graph V} {f : Frame V}
  {W J L : List V} {v x : V} {p : Part V} {boundary : V → Prop}

structure Child (G : Graph V) (W J : List V) (v : V) : Prop where
  unique : Unique G (holes J v)
  localCut : ∀ c, G.pos c → ∀ i ∈ J, c i → ∀ y ∈ W, c y → y ∈ J
  odd : ∀ c, G.pos c → c v → ∃ xs : List V,
    xs.Nodup ∧ xs.length % 2 = 1 ∧ ∀ i, i ∈ xs ↔ i ∈ J ∧ c i

structure Dictionary (G : Graph V) (f : Frame V) (W : List V) : Prop where
  input : ∀ I v, I ⊆ W → f.input I → I.head? = some v → Child G W I v
  output : ∀ J v, J ⊆ W → f.output J → J.getLast? = some v → Child G W J v

variable [DecidableEq V]

theorem receive (i : Receiver f G W p) :
    Only G p.i p.y (fun j => i.exit j ∧ i.ord.idxOf p.y ≤ i.ord.idxOf j) := by
  intro Z elig allow m M
  have a := i.gate
  obtain ⟨z,hz,del⟩ := pending M a.nd a.odd
  have eq : ∀ j, Z j → j = p.y := by
    intro j hj
    obtain ⟨mem,ex,late⟩ := elig j hj
    have cut : OneCut G p.i p.i := by
      rcases a.cut with c|⟨c,hc,e⟩
      · exact .inl c
      · exact .inr ⟨c,hc,fun j h => e j (a.inc h)⟩
    exact a.br5 j mem ex late m (strip M (fun _ h => h) cut allow a.nd a.odd (.inr ⟨mem,hj⟩))
  exact fun j => ⟨eq j,fun e => (e.trans (eq _ del).symm).symm ▸ del⟩

def build (dict : Dictionary G f W)
    (d : Sender f G W boundary J v) (e : Link f v p) (i : Receiver f G W p)
    (a : J ⊆ W) (out : f.output J) (ending : J.getLast? = some v)
    (nd : (J ++ (cells p ++ L)).Nodup)
    (inc : J ++ (cells p ++ L) ⊆ W)
    (time : f.rank v < f.rank x) : Step G f W [] (f.rank x) J v p L where
  ok := late f d.port v
  allow := fun j => i.exit j ∧ i.ord.idxOf p.y ≤ i.ord.idxOf j
  useJ := by
    have old := dict.output J v a out ending
    exact ⟨d.member,a,d.isolated,old.odd,old.unique,d.br5⟩
  useI := by
    have old := dict.input p.i p.y i.gate.inc e.pd0i e.iy
    exact ⟨i.gate.point,i.gate.inc,old.localCut,old.odd,old.unique,receive i⟩
  small := i.gate.cut
  pd := e
  earlier := by
    intro k hk j hj he
    have w := inc (List.mem_append.mpr (.inr hj))
    have nj : j ∉ J := fun h => separate nd h hj
    rcases d.exit k hk j w nj he with a|a
    case inr => exact .inr a
    by_cases r : f.rank k < f.rank v
    · exact .inr ⟨d.label _ hk a,r⟩
    · exact .inl ⟨a,Nat.le_of_not_gt r⟩
  receive := by
    intro j hj ed
    have ni : v ∉ p.i := fun h => separate nd d.member
      (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h))))
    have ok := i.outside j hj v (a d.member) ni e ed
    by_cases lt : i.ord.idxOf j < i.ord.idxOf p.y
    · exact .inr (i.before j hj ok lt)
    · exact .inl ⟨ok,Nat.le_of_not_gt lt⟩
  opposite := by simp [Ports]
  scanned := time

theorem forward_arm (dict : Dictionary G f W)
    (r : Route f G W boundary (legal f G W boundary) J v L x)
    (out : f.output J) (ending : J.getLast? = some v)
    (nd : (J ++ L).Nodup) (inc : J ++ L ⊆ W) :
    Arm G f W [] (f.rank x) (Final (W:=W) G) J v L x := by
  induction r with
  | stop d =>
    have sub : _ := inc
    rw [List.append_nil] at sub
    exact Arm.last ⟨d.member,sub,(dict.output _ _ sub out ending).unique⟩
  | @next J v p L x d e i _ t ih =>
    have a : J ⊆ W := fun _ h => inc (List.mem_append.mpr (.inl h))
    have time := Nat.lt_of_lt_of_le e.order (increasing (path t))
    apply Arm.next (build dict d e i a out ending nd inc time)
    simp only [cells,List.append_assoc] at nd inc
    exact ih e.pd0j e.jx (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1
      (ParityBRPath.suffix (ParityBRPath.suffix inc))

theorem both (scene : Scene G f) (dict : Dictionary G f W)
    (r : Route f G W boundary (legal f G W boundary) J v L x)
    (out : f.output J) (ending : J.getLast? = some v) (route : W = J ++ L) (nd : W.Nodup) :
    Unique G (holes W x) ∧ Only G W x (late f boundary x) := by
  have a := forward_arm dict r out ending (route ▸ nd) (fun i hi => route.symm ▸ hi)
  have eq : G.edge = f.edge := funext fun i => funext fun j => propext (scene.edge i j)
  exact ⟨route.symm ▸ (one_branch scene a (route ▸ nd)).2.2,
    ParityBRSecond.br5 eq r route nd⟩

/-- Queue order on the links of each of the two arms. -/
def prior_to (f : Frame V) (time : Nat) (_ : V) (_ : List V) (v : V) (_ : Part V) :=
  f.rank v < time

variable {O K B : List V} {u y : V} {time : Nat}

omit [DecidableEq V] in
theorem outer (d : Sender f G W boundary J v)
    (side : O ⊆ W) (away : ∀ i ∈ J, i ∉ O) :
    Ports G f O J v (late f d.port v) := by
  intro i hi j hj he
  have outside : j ∉ J := fun h => away _ h hj
  rcases d.exit i hi j (side hj) outside he with port|old
  · refine ⟨d.label _ hi port,?_⟩
    by_cases early : f.rank i < f.rank v
    · exact .inr early
    · exact .inl ⟨port,Nat.le_of_not_gt early⟩
  · exact ⟨old.1,.inr old.2⟩

theorem meeting_arm (dict : Dictionary G f W)
    (r : Route f G W boundary (prior_to f time) J v L x)
    (out : f.output J) (ending : J.getLast? = some v)
    (nd : (J ++ L).Nodup) (inc : J ++ L ⊆ W)
    (side : O ⊆ W) (away : ∀ i ∈ J ++ L, i ∉ O) :
    Arm G f W O time (End G f W O) J v L x := by
  induction r with
  | @stop J v d =>
    rw [List.append_nil] at inc away
    have old := dict.output J v inc out ending
    exact Arm.last ⟨_,⟨d.member,inc,d.isolated,old.odd,old.unique,d.br5⟩,outer d side away⟩
  | @next J v p L x d e i good t ih =>
    have a : J ⊆ W := fun _ h => inc (List.mem_append.mpr (.inl h))
    have next := Nat.lt_of_lt_of_le e.order (increasing (path t))
    let b := build dict d e i a out ending nd inc next
    let step : Step G f W O time J v p L :=
      ⟨b.ok,b.allow,b.useJ,b.useI,b.small,b.pd,b.earlier,b.receive,
        outer d side (fun _ h => away _ (List.mem_append.mpr (.inl h))),good⟩
    apply Arm.next step
    simp only [cells,List.append_assoc] at nd inc away
    apply ih e.pd0j e.jx (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1
      (ParityBRPath.suffix (ParityBRPath.suffix inc))
    exact fun i hi => away i (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hi))))

/-- Pair two PD routes with the same local dictionary used in Case 2.
No new BR4 assertion about a compound route is needed. -/
theorem pair_routes (scene : Scene G f) (dict : Dictionary G f W)
    {other : V → Prop}
    (a : Route f G W boundary (prior_to f (f.rank x)) J v L x)
    (b : Route f G W other (prior_to f (f.rank x)) K u B y)
    (oJ : f.output J) (eJ : J.getLast? = some v)
    (oK : f.output K) (eK : K.getLast? = some u)
    (inc : (J ++ L) ++ (K ++ B) ⊆ W) (nd : ((J ++ L) ++ (K ++ B)).Nodup)
    (sweep : Sweep G f (J ++ L) (K ++ B) (f.rank x))
    (chosen : Chosen G f (K ++ B) x y) :
    Unique G (fun i => i ∈ (J ++ L) ++ (K ++ B)) := by
  obtain ⟨l,r,dis⟩ := List.nodup_append.mp nd
  have left : J ++ L ⊆ W := fun _ hi => inc (List.mem_append.mpr (.inl hi))
  have right : K ++ B ⊆ W := fun _ hi => inc (List.mem_append.mpr (.inr hi))
  exact joined scene x y
    (meeting_arm dict a oJ eJ l left right (fun i h t => dis i h i t rfl))
    (meeting_arm dict b oK eK r right left (fun i h t => dis i t i h rfl))
    nd sweep chosen

#print axioms receive
#print axioms forward_arm
#print axioms both
#print axioms outer
#print axioms meeting_arm
#print axioms pair_routes
end ParityBRRoute
