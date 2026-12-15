import PortChartBraid
import ForestPortLift

/-!
# Paths ending on a forward unit

Remove the terminal odd word first and stop immediately after the
last incoming word. This leaves no plus-plus edge. For switched
exits the final word can contain the original collision endpoint
as an interior vertex; deleting just its new endpoint would not
justify ignoring that extra edge.
-/
namespace PortChart.Exit.Branch
open ParitySenderTrack ParitySenderPair ParityGuard ParityUnits ParityBR ParityBRUnique
variable {V K L P : Type} {g : Frame V K P} {u : Units g L}
  {G : Graph V} {v w x y r i j z : V} {a b : K} {as bs W J : List V} {A : Atlas u G}

theorem localHead (l : Way u v as x) (d : Local A)
    (sub : W ⊆ arm A v as) : Port G W (A.J v) v := by
  apply transport d (d.out v (start l))
  intro i hi j hj eq
  have k := ((A.output _ (start l)).2 i hi).1
  apply (List.mem_append.mp (sub hj)).resolve_right
  intro q
  have gt := deeper A l q
  rw [←eq,k] at gt
  exact Nat.lt_irrefl _ gt

theorem localGate (sz : g.role z = .plus) (e : u.prev (g.block z) = some v)
    (l : Way u z as x) (d : Local A)
    (sub : W ⊆ arm A v (z::as)) :
    Port G W (A.I z) (A.gate z) ∧ OneCut G W (A.I z) := by
  have same (i : V) (mi : i∈A.I z) (j : V) (mj : j∈W)
      (eq : g.block i=g.block j) : j∈A.I z++A.J z := by
    have k : g.block j=g.block z := eq.symm.trans ((A.input _ _ sz e).2.2 _ mi).1
    have h := sub mj
    rw [arm,tail_step,arm] at h
    rcases List.mem_append.mp h with left|right
    · have lt := (u.parent _ _ sz e).2
      rw [←k,((A.output _ (u.parent _ _ sz e).1).2 _ left).1] at lt
      exact False.elim (Nat.lt_irrefl _ lt)
    rw [←List.append_assoc] at right
    exact (List.mem_append.mp right).resolve_right (fun q =>
      Nat.lt_irrefl _ (show u.depth (g.block z)<u.depth (g.block z)
        from by have lt:=deeper A l q;rw [k] at lt;exact lt))
  obtain ⟨port,cut⟩ := d.ins z v sz e
  refine ⟨transport d port same,?_⟩
  rcases cut with one|⟨c,hc,inside⟩
  · exact .inl one
  have m := (A.input z v sz e).1
  have cg := (inside _ (List.mem_append_left _ m)).mpr m
  exact .inr ⟨c,hc,fun j hj=>⟨fun cj =>
    (inside j (same _ m j hj (d.confined _ hc _ j cg cj))).mp cj,
    fun h => (inside _ (List.mem_append_left _ h)).mpr h⟩⟩


def Clear (g : Frame V K P) (G : Graph V) (W : List V) :=
  ∀ i∈W,∀ j∈W,g.role i=.plus → g.role j=.plus → g.block i≠g.block j → ¬G.edge i j

theorem Clear.restrict (h : Clear g G W) (s : J ⊆ W) : Clear g G J :=
  fun _ hi _ hj => h _ (s hi) _ (s hj)

variable [DecidableEq K] {Z : List V}

theorem oneStep (sz : g.role z=.plus) (pr : u.prev (g.block z)=some v)
    (l : Way u z as x) (d : Local A)
    (sub : A.J v ++ (A.I z ++ Z) ⊆ arm A v (z::as))
    (nd : (A.J v ++ (A.I z ++ Z)).Nodup)
    (calm : Clear g G (A.J v ++ (A.I z ++ Z)))
    (tailOk : Unique G (fun i => i∈Z)) :
    Unique G (fun i=>i∈A.J v ++ (A.I z ++ Z)) := by
  let W := A.J v ++ (A.I z ++ Z)
  have s := Way.next sz pr l
  have p := localHead s d sub
  have ⟨q,cut⟩ := localGate sz pr l d sub
  have known := A.input _ _ sz pr
  have left : A.J v ⊆ W := fun _ m => List.mem_append_left _ m
  have right : A.I z ⊆ W := fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  have ⟨_,next,noJ⟩ := List.nodup_append.mp nd
  have noI := (List.nodup_append.mp next).2.2
  apply extend (v:=v) (s:=A.gate z) (J:=A.J v) (I:=A.I z) (W:=W)
    (ok:=fun i=>i=v) (ok':=fun j=>j=A.gate z) _ tailOk
  refine ⟨⟨fun _ h=>h,fun _=>by simp only [List.mem_append],?_,?_,?_⟩,
    block p left (A.output _ (start s)).1,block q right known.1,.inl cut,
    known.2.1,A.rev _ _ known.2.1,?_⟩
  · exact fun _ hi hj=>noJ _ hi _ (List.mem_append_left _ hj) rfl
  · exact fun _ hi hj=>noJ _ hj _ (List.mem_append_right _ hi) rfl
  · exact fun _ hi hj=>noI _ hj _ hi rfl
  intro i hi j hj off edge
  have on := (List.mem_append.mp (sub hj)).resolve_left off
  obtain ⟨eq,hg⟩ := (gateOrSender s hi on edge).resolve_left
    (fun h=>calm i (left hi) _ hj h.1 h.2.1 h.2.2 edge)
  exact ⟨eq,fun _ => ⟨hg.symm ▸ known.1,hg⟩⟩

def seat (A : Atlas u G) (v : V) (as : List V) (w : V) :=
  arm A v as ++ A.I w

omit [DecidableEq K] in
theorem pieces (A : Atlas u G) (v : V) (as : List V) (w : V) :
    arm A v (as++[w]) = seat A v as w ++ A.J w := by
  simp [arm,tail,seat,List.append_assoc]

theorem terminal (l : Way u v as x) (sw : g.role w=.plus)
    (pr : u.prev (g.block w)=some x) (d : Local A)
    (calm : Clear g G (seat A v as w)) :
    Unique G (fun i=>i∈seat A v as w) := by
  have nd : (seat A v as w).Nodup := by
    have h := distinct (ParitySenderTrack.append l sw pr) d
    rw [pieces] at h
    exact (List.nodup_append.mp h).1
  have on : seat A v as w ⊆ arm A v (as++[w]) := by
    rw [pieces]
    exact fun _ m=>List.mem_append_left _ m
  induction l with
  | @last x sx =>
    have base : Unique G (fun i=>i∈([] : List V)) :=
      retype (fun _=>by simp) (empty G)
    have eq : seat A x [] w = A.J x ++ (A.I w ++ []) := by simp [seat,arm,tail]
    rw [eq] at calm nd on ⊢
    exact oneStep sw pr (.last sw) d on nd calm base
  | @next v z as x sz e l ih =>
    have eq : seat A v (z::as) w = A.J v ++ (A.I z ++ seat A z as w) := by
      simp only [seat,arm,tail_step,List.append_assoc]
    rw [eq] at calm nd on ⊢
    have sub : seat A z as w ⊆ arm A z (as++[w]) := by
      rw [pieces]
      exact fun _ m=>List.mem_append_left _ m
    have small : seat A z as w ⊆ A.J v ++ (A.I z ++ seat A z as w) :=
      fun _ m => List.mem_append_right _ (List.mem_append_right _ m)
    exact oneStep sz e (ParitySenderTrack.append l sw pr) d on nd calm
      (ih pr (calm.restrict small) (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1 sub)

omit [DecidableEq K] in
theorem cap (used : z∈J) (inside : J ⊆ W) (word : Port G W J z)
    (wall : OneCut G W J) (partition : W.Perm (Z++J))
    (nd : W.Nodup) (before : Unique G (fun i=>i∈Z)) :
    Unique G (holes W z) := by
  classical
  let B := W.erase z
  have on : ∀ i, i∈B ↔ holes W z i := fun i => nd.mem_erase_iff.trans and_comm
  have notThere : z∉B := fun m=>((on _).mp m).2 rfl
  have slot : ForestPortLift.Piece G W B J z := by
    refine ⟨word,inside,used,List.erase_subset,wall,?_,fun e=>False.elim (notThere e)⟩
    exact fun _ h=>(on _).mpr ⟨inside h.1,h.2⟩
  have apart := (List.nodup_append.mp (partition.nodup_iff.mp nd)).2.2
  have rest : ForestPortLift.residual B J z Z := by
    intro i
    have here : i∈W ↔ i∈Z ∨ i∈J := partition.mem_iff.trans List.mem_append
    rw [on]
    constructor
    · intro m
      have miss : i∉J := fun e=>apart i m i e rfl
      exact ⟨⟨here.mpr (.inl m),fun e=>miss (e.symm ▸ used)⟩,fun e=>miss e.1⟩
    rintro ⟨⟨h,ne⟩,off⟩
    exact (here.mp h).resolve_right (fun e=>off ⟨e,ne⟩)
  exact retype on (ForestPortLift.liftOne slot rest before)

theorem leading (l : Way u v as x) (sw : g.role w=.plus)
    (pr : u.prev (g.block w)=some x) (d : Local A)
    (calm : Clear g G (seat A v as w))
    (wall : OneCut G (arm A v (as++[w])) (A.J w))
    (port : Port G (arm A v (as++[w])) (A.J w) w) :
    Unique G (holes (arm A v (as++[w])) w) := by
  have nd := distinct (ParitySenderTrack.append l sw pr) d
  have inc : A.J w ⊆ arm A v (as++[w]) := by
    rw [pieces]
    exact fun _ m=>List.mem_append_right _ m
  exact cap (A.output _ sw).1 inc port wall (by rw [pieces]) nd (terminal l sw pr d calm)

omit [DecidableEq K] in
theorem earlier (t : Way u v as x) : ∀ k∈(v::as).map g.block,
    u.depth k≤u.depth (g.block x) := by
  induction t with
  | last => exact fun k m=>Nat.le_of_eq (congrArg _ (List.mem_singleton.mp m))
  | next sz e h ih =>
    intro k m
    rcases List.mem_cons.mp m with eq|later
    · subst k
      exact (higher (Way.next sz e h)).1
    exact ih k later

theorem clearAbove {x' : V} (l : Way u v as x) (wpos : g.role w=.plus)
    (pr : u.prev (g.block w)=some x)
    (sx : g.role x'=.plus) (sy : g.role y=.plus)
    (other : g.block x'≠g.block y) (edge : G.edge x' y)
    (upper : u.depth (g.block w)≤u.depth (g.block x'))
    (quiet : ∀i∈A.I w,g.role i≠.plus) :
    Clear g G (seat A v as w) := by
  have less (i : V) (mi : i∈seat A v as w) (si : g.role i=.plus) : i≠x' := by
    have early := (List.mem_append.mp mi).resolve_right (fun m=>quiet i m si)
    have on := owner l early
    have h := earlier l _ on
    have lt := (u.parent _ _ wpos pr).2
    intro e
    rw [e] at h
    omega
  intro i mi j mj si sj ne e
  exact (collision A si sj sx sy ne other e edge).elim (fun a=>less i mi si a.1)
    (fun a=>less j mj sj a.2)

#print axioms localHead
#print axioms localGate
#print axioms Clear.restrict
#print axioms oneStep
#print axioms pieces
#print axioms terminal
#print axioms cap
#print axioms leading
#print axioms earlier
#print axioms clearAbove
end PortChart.Exit.Branch
