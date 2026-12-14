import PeelCount
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Find the first row with count one. All rows in the preceding
prefix have count at least two. Only the degree array is scanned. -/
namespace PeelFindRow
open PeelCode PeelArray PeelCount
variable {e : Scope} {x : State} {p d i : Nat} {L R T : List Nat}

def bump : Cmd := .atom (.inc 15) ;;ₘ .atom (.inc 17) ;;ₘ .atom (.get 13 17)
def search := Cmd.loop 14 13 bump
def find : Cmd := .atom (.mov 15 2) ;;ₘ .atom (.mov 17 8) ;;ₘ .atom (.get 13 17) ;;ₘ
  search ;;ₘ .atom (.get 0 15)

structure Found (x y : State) (p d : Nat) : Prop where
  data : y.a=x.a
  fixed : ∀ k, k≠13 → k≠15 → k≠17 → y.r k=x.r k
  atR : y.r 15=p
  atD : y.r 17=d

theorem go (fit : Fits e d (L.length+1))
    (cells : Block x.a d (degrees e (L++i::R) T))
    (more : ∀ j∈L, 1<degree e j T) (unit : degree e i T=1)
    (rp : x.r 15=p) (dp : x.r 17=d) (one : x.r 14=1) (cur : x.r 13=x.a d) :
    ∃ y, Run e search x y (L.length*5+1) ∧ Found x y (p+L.length) (d+L.length) := by
  induction L generalizing x d p with
  | nil =>
    have first : x.a d=degree e i T := cells.1
    exact ⟨x,.stop (by omega),rfl,fun _ _ _ _ => rfl,rp,dp⟩
  | cons j L ih =>
    have first : x.a d=degree e j T := cells.1
    have many := more j List.mem_cons_self
    rw [List.length_cons] at fit
    unfold Fits at fit
    let a := x.set 15 (x.r 15+1)
    let b := a.set 17 (a.r 17+1)
    let z := b.set 13 (b.a (b.r 17))
    have run : Run e bump x z 3 := (Run.inc e x 15).seq ((Run.inc e a 17).seq
      (Run.get b 13 17 (by simp [b,a,Scope.valid,dp];omega)))
    obtain ⟨y,g,v⟩ := ih (x:=z) (d:=d+1) (p:=p+1) (by unfold Fits;omega) cells.2
      (fun _ h => more _ (List.mem_cons_of_mem j h)) (by simp [z,b,a,rp]) (by simp [z,b,a,dp])
      one (by simp [z,b,a,dp])
    rw [List.length_cons]
    refine ⟨y,(Run.again (by omega) run g).mono (by omega),v.data,?_,?_,?_⟩
    · intro k h a' b';rw [v.fixed _ h a' b'];simp [z,b,a,h,a',b']
    · rw [v.atR];omega
    rw [v.atD];omega

structure Output (x y : State) (p d i : Nat) : Prop where
  data : y.a=x.a
  fixed : ∀ k, 2≤k → k≤12 ∨ k=14 → y.r k=x.r k
  atR : y.r 15=p
  atD : y.r 17=d
  row : y.r 0=i

theorem run (fr : Fits e p (L.length+1)) (fd : Fits e d (L.length+1))
    (rows : Block x.a p (L++i::R)) (cells : Block x.a d (degrees e (L++i::R) T))
    (more : ∀ j∈L, 1<degree e j T) (unit : degree e i T=1)
    (rp : x.r 2=p) (dp : x.r 8=d) (one : x.r 14=1) :
    ∃ y, Run e find x y (L.length*5+5) ∧ Output x y (p+L.length) (d+L.length) i := by
  let a := x.set 15 (x.r 2)
  let b := a.set 17 (a.r 8)
  let z := b.set 13 (b.a (b.r 17))
  have hv : e.valid (b.r 17) := by unfold Fits at fd;simp [b,a,dp,Scope.valid];omega
  obtain ⟨y,g,v⟩ := go (x:=z) (p:=p) fd cells more unit (by simp [z,b,a,rp]) (by simp [z,b,a,dp])
    one (by simp [z,b,a,dp])
  have hx : e.valid (y.r 15) := by unfold Fits at fr;rw [v.atR];unfold Scope.valid;omega
  let u := y.set 0 (y.a (y.r 15))
  refine ⟨u,((Run.mov e x 15 2).seq ((Run.mov e a 17 8).seq
    ((Run.get b 13 17 hv).seq (g.seq (Run.get y 0 15 hx))))).mono (by omega),v.data,?_,v.atR,v.atD,?_⟩
  · intro k h j
    simp [u,show k≠0 by omega,v.fixed _ (by omega : k≠13) (by omega) (by omega),
      z,b,a,show k≠13 by omega,show k≠17 by omega,show k≠15 by omega]
  simp [u,v.atR,v.data,z,b,a,rows.cut.2.1]

#print axioms go
#print axioms run
end PeelFindRow
