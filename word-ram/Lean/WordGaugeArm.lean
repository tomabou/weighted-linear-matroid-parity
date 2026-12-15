import WordGaugePresence
namespace WordOrbit.Stamp.Arm
open ParityGuard ParityUnits ParitySenderTrack ParityGrowthFork ForestLine.Executable
set_option maxHeartbeats 2600000
variable {Q : Type} {g : Frame Nat Nat Q} {u : Units g Nat}
  {x y k i j n : Nat} {xs ys : List Nat} {c : Cutout}

/-- Encoded sender at a given ancestor block. The depth is proof-side only. -/
def find (u : Units g Nat) (k : Nat) : Nat→Nat→Nat
  | 0,_=>0
  | n+1,x=>if g.block x=k then x+1 else
    match u.prev (g.block x) with
    | none=>0
    | some y=>find u k n y

theorem stable (sx : g.role x=.plus) (high : u.depth (g.block x)<n) :
    find u k n x=find u k (u.depth (g.block x)+1) x := by
  generalize eh:u.depth (g.block x)=d at high
  induction d using Nat.strongRecOn generalizing x n with
  | ind d ih=>
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    rw [find,find]
    split
    · rfl
    cases e:u.prev (g.block x) with
    | none=>rfl
    | some y=>
      obtain ⟨s,lt⟩:=u.parent _ _ sx e
      exact (ih (u.depth (g.block y)) (by omega) s (n:=m) rfl (by omega)).trans
        (ih (u.depth (g.block y)) (by omega) s (n:=d) rfl (by omega)).symm

def hit (u : Units g Nat) (k x : Nat) := find u k (u.depth (g.block x)+1) x

theorem unfoldHit (sx : g.role x=.plus) :
    hit u k x=if g.block x=k then x+1 else
      match u.prev (g.block x) with
      | none=>0
      | some y=>hit u k y := by
  unfold hit;rw [find]
  split
  · rfl
  cases e:u.prev (g.block x) with
  | none=>rfl
  | some y=>exact stable (u.parent _ _ sx e).1 (u.parent _ _ sx e).2

theorem under (sx : g.role x=.plus) (lt : u.depth (g.block x)<u.depth k) :
    hit u k x=0 := by
  generalize e:u.depth (g.block x)=n at lt
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih=>
    rw [unfoldHit sx,ite_eq_right (by rintro h; rw [←e,h] at lt;omega)]
    cases q:u.prev (g.block x) with
    | none=>rfl
    | some y=>
      obtain ⟨s,l⟩:=u.parent _ _ sx q
      exact ih (u.depth (g.block y)) (by omega) s rfl (by omega)

theorem along (w : Way u i xs x) :
    (k∈xs.map g.block → hit u k x≠0) ∧ (k∉xs.map g.block → hit u k x=hit u k i) := by
  induction w with
  | last => simp
  | @next i j xs x sj e w ih=>
    simp only [List.map_cons,List.mem_cons]
    constructor
    · rintro (rfl | m)
      · by_cases m:g.block j∈xs.map g.block
        · exact ih.1 m
        rw [ih.2 m,unfoldHit sj,ite_eq_left rfl]
        omega
      exact ih.1 m
    intro m
    rw [ih.2 (by grind),unfoldHit sj,ite_eq_right (by grind),e]

theorem apart (w : Fork u x y c) : hit u k x≠hit u k y ↔ k∈c.keys g.block := by
  have l:=along (k:=k) w.left
  have r:=along (k:=k) w.right
  have un:=w.unique
  rw [List.map_append,List.map_reverse,List.nodup_append] at un
  have dis : k∈c.xs.map g.block → k∈c.ys.map g.block → False :=
    fun m e=>un.2.2 _ m _ (List.mem_reverse.mpr e) rfl
  have shared:=w.share
  simp only [Cutout.keys,List.map_append,List.map_reverse]
  by_cases ml:k∈c.xs.map g.block
  · have mr:=dis ml
    have z:=higherThan w.left ml
    rw [shared] at z
    rw [r.2 mr,under (ParitySenderTrack.start w.right) z]
    split <;> simp [ml,l.1 ml]
  by_cases mr:k∈c.ys.map g.block
  · have z:=higherThan w.right mr
    rw [←shared] at z
    rw [l.2 ml,under (ParitySenderTrack.start w.left) z]
    split <;> simp [mr,Ne.symm (r.1 mr)]
  rw [l.2 ml,r.2 mr,unfoldHit (ParitySenderTrack.start w.left),unfoldHit (ParitySenderTrack.start w.right),shared]
  split <;> simp <;> grind

#print axioms apart
end WordOrbit.Stamp.Arm
