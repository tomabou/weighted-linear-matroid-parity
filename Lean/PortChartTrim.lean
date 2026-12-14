import PortChartTerminalArm

/-!
# Replacing the old exterior output word by its one-point copy

The physical new tip copies one sender, not an entire path in
the sending unit. Trimming at the old sender is done before any
graph relabelling. The input port on that old unit only shrinks
its ambient word.
-/
namespace PortChart.Exit.Branch
open ParitySenderTrack ParitySenderPair ParityGuard ParityUnits ParityBR ParityBRUnique
variable {V K L P : Type} {g : Frame V K P} {u : Units g L}
  {G : Graph V} {v w x y r i j z : V} {a b : K} {as bs W J : List V} {A : Atlas u G}

variable [DecidableEq V]

def trim (A : Atlas u G) (r : V) : Atlas u G where
  J := fun v=>if v=r then [v] else A.J v
  I := A.I
  gate := A.gate
  rev := A.rev
  shift := A.shift
  tight := A.tight
  output := by
    intro v sv
    split
    · refine ⟨List.mem_cons_self,?_⟩
      intro i m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨rfl,fun _ _ _=>sv⟩
    exact A.output _ sv
  input := by
    intro v t sv e
    obtain ⟨m,h,compat⟩ := A.input v t sv e
    refine ⟨m,h,?_⟩
    intro i mi
    obtain ⟨same,off,later⟩ := compat _ mi
    refine ⟨same,?_,later⟩
    split
    · exact fun q=>off ((List.mem_singleton.mp q).symm ▸ (A.output _ sv).1)
    exact off
  listed := A.listed

theorem trimLocal (d : Local A) (r : V) : Local (trim A r) := by
  refine ⟨d.confined,?_,?_⟩
  · intro v sv
    by_cases eq : v=r
    · have p := singleton G [v] v (fun _=>True) List.mem_cons_self
        (fun _ _ _ _ h _=>List.mem_singleton.mp h)
      simp only [trim,ite_eq_left eq]
      exact ⟨by simp,rfl,p.br4,p.isolated,p.odd⟩
    simpa only [trim,ite_eq_right eq] using d.out v sv
  intro v z sv eq
  obtain ⟨p,w⟩ := d.ins _ _ sv eq
  have sub : A.I v ++ (trim A r).J v ⊆ A.I v ++ A.J v := by
    intro i h
    apply List.mem_append.mpr
    rcases List.mem_append.mp h with m|m
    · exact .inl m
    right
    simp only [trim] at m
    split at m
    · exact (List.mem_singleton.mp m).symm ▸ (A.output _ sv).1
    exact m
  exact ⟨transport d p (fun _ _ _ m _=>sub m),ForestPortLift.shrinkWall w sub⟩

theorem trimWord (l : Way u r as x) :
    arm (trim A r) r as = r :: tail A as := by
  have eq : tail (trim A r) as = tail A as := by
    unfold tail
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have neq : j≠r := by
      obtain ⟨xs,ys,e⟩ := List.mem_iff_append.mp hj
      subst as
      have p : g.role j=.plus := by
        clear hj
        induction xs generalizing r with
        | nil => cases l with | next s _ _ => exact s
        | cons i xs ih => cases l with | next _ _ q => exact ih q
      have m : j∈tail A (xs++j::ys) := by
        simp only [tail,List.flatMap_append,List.flatMap_cons]
        exact List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_right _ (A.output _ p).1))
      exact fun e=>Nat.lt_irrefl _ (by have lt:=deeper A l m;rw [e] at lt;exact lt)
    simp only [trim,ite_eq_right neq]
  rw [arm,eq]
  simp [trim]

theorem trimKeeps (l : Way u r (z::as) x) :
    arm (trim A r) z as = arm A z as := by
  have a := trimWord (A:=A) l
  rw [arm,tail_step,tail_step] at a
  simp only [show (trim A r).J r=[r] by simp [trim],List.cons_append,List.nil_append,
    List.cons.injEq,true_and] at a
  exact List.append_cancel_left a

theorem trimAway (A : Atlas u G) (off : r∉v::as) :
    arm (trim A r) v as=arm A v as := by
  have neq : v≠r := fun h=>off (List.mem_cons.mpr (.inl h.symm))
  have eq : tail (trim A r) as = tail A as := by
    rw [tail,tail,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j mj
    have nj : j≠r := fun h=>off (List.mem_cons_of_mem _ (h ▸ mj))
    simp only [trim,ite_eq_right nj]
  rw [arm,eq]
  simp only [arm,trim,ite_eq_right neq]

omit [DecidableEq V] in
theorem finalSeparated (d : Local A) (l : Way u r as x) (sw : g.role w=.plus)
    (pr : u.prev (g.block w)=some x) {c : V→Prop} (pos : G.pos c)
    (h : i∈A.J w) (ci : c i) (mj : j∈seat A r as w) : ¬c j := by
  intro cj
  rcases List.mem_append.mp mj with early|last
  · have cut := d.confined _ pos _ _ ci cj
    have lag := earlier l _ (owner l early)
    have lt := (u.parent _ _ sw pr).2
    rw [←cut,((A.output _ sw).2 _ h).1] at lag
    omega
  have p := (d.ins _ _ sw pr).1
  exact ((A.input _ _ sw pr).2.2 i
    (p.child.localCut _ pos _ last cj _ (List.mem_append_right _ h) ci)).2.1 h

def Lock (G : Graph V) (J : List V) :=
  Few (fun i=>i∈J) ∨ ∃ c,G.pos c ∧ ∀ i∈J,c i

omit [DecidableEq V] in
theorem shield (d : Local A) (l : Way u r as x) (sw : g.role w=.plus)
    (pr : u.prev (g.block w)=some x) (lock : Lock G (A.J w)) :
    let W := arm A r (as++[w])
    OneCut G W (A.J w) ∧ Port G W (A.J w) w := by
  dsimp only
  rw [pieces]
  constructor
  · rcases lock with one|⟨c,pos,all⟩
    · exact .inl one
    refine .inr ⟨c,pos,fun i h=>⟨fun ci=>?_,all i⟩⟩
    have m := (A.output _ sw).1
    exact (List.mem_append.mp h).resolve_left
      (fun q=>finalSeparated d l sw pr pos m (all _ m) q ci)
  have p := d.out w sw
  exact ⟨p.nd,p.odd,p.child.unique,fun _ pos _ h ci _ mj cj =>
    (List.mem_append.mp mj).resolve_left
      (fun q=>finalSeparated d l sw pr pos h ci q cj),p.child.odd⟩

variable [DecidableEq K]

theorem forwardMatch (l : Way u r as v) (sw : g.role w=.plus)
    (pr : u.prev (g.block w)=some v) (d : Local A)
    (sx : g.role x=.plus) (sy : g.role y=.plus)
    (other : g.block x≠g.block y) (edge : G.edge x y)
    (upper : u.depth (g.block w)≤u.depth (g.block x))
    (quiet : ∀i∈A.I w,g.role i≠.plus) (lock : Lock G (A.J w)) :
    let W := r :: tail A (as++[w])
    W.Nodup ∧ Unique G (holes W w) := by
  have way := ParitySenderTrack.append l sw pr
  have step := (u.parent _ _ sw pr).2
  have unequal : w≠r := by
    intro e
    rw [e] at step
    have := (higher l).1
    omega
  have localTrim := trimLocal d r
  have ok : Lock G ((trim A r).J w) := by simpa only [trim,ite_eq_right unequal] using lock
  have ⟨wall,p⟩ := shield localTrim l sw pr ok
  have clear := clearAbove (A:=trim A r) l sw pr sx sy other edge upper quiet
  dsimp only
  rw [←trimWord way]
  exact ⟨distinct way localTrim,leading l sw pr localTrim clear wall p⟩

theorem reverseMatch (l : Way u r as x) (b : Way u w bs y)
    (nd : ((r::as).map g.block ++ (w::bs).map g.block).Nodup)
    (edge : G.edge x y) (d : Local A) :
    let W := r :: (tail A as ++ arm A w bs)
    W.Nodup ∧ Unique G (fun i=>i∈W) := by
  have off : r∉w::bs := fun m=>(List.nodup_append.mp nd).2.2 _
    List.mem_cons_self _ (List.mem_map_of_mem m) rfl
  have z := braid l b nd edge (trimLocal d r)
  dsimp only at z
  rw [trimWord l,trimAway _ off,List.cons_append] at z
  exact z

#print axioms trimLocal
#print axioms trimWord
#print axioms trimKeeps
#print axioms trimAway
#print axioms finalSeparated
#print axioms shield
#print axioms forwardMatch
#print axioms reverseMatch
end PortChart.Exit.Branch
