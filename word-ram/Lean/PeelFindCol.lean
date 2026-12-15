import PeelArray
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Scan raw column names up to the first nonzero cell in the selected
row. A zero entry advances the cursor without changing the found bit. -/
namespace PeelFindCol
open PeelCode PeelArray
variable {e : Scope} {x : State} {p i j : Nat} {L R : List Nat}

def bump : Cmd := .atom (.get 1 16) ;;ₘ .probe true 22 ;;ₘ .atom (.inc 16)
def search := Cmd.loop 22 14 bump
def find : Cmd := .atom (.mov 16 4) ;;ₘ .atom (.set 22 0) ;;ₘ search ;;ₘ .atom (.dec 16)

structure Found (x y : State) (p j : Nat) : Prop where
  data : y.a=x.a
  fixed : ∀ k, k≠1 → k≠16 → k≠22 → y.r k=x.r k
  atC : y.r 16=p
  col : y.r 1=j

theorem step (h : e.valid p) (data : x.a p=j) (l : i<e.N) (r : j<e.N)
    (row : x.r 0=i) (cp : x.r 16=p) (init : x.r 22=0) :
    ∃ y, Run e bump x y 3 ∧ Found x y (p+1) j ∧ y.r 22=(e.lit i j).toNat := by
  let u := x.set 1 (x.a (x.r 16))
  let z := tested e u true 22
  let y := z.set 16 (z.r 16+1)
  refine ⟨y,(Run.get x 1 16 (by rw [cp];exact h)).seq
    ((Run.probe u true 22 (by simp [u,row,l]) (by simp [u,cp,data,r])).seq (Run.inc e z 16)),?_,?_⟩
  · refine ⟨by simp [y,z,u],?_,by simp [y,z,u,changed,cp],by simp [y,z,u,changed,cp,data]⟩
    intro k a b c;simp [y,z,u,changed,a,b,c]
  simp [y,z,u,changed,cp,data,row,init]

theorem go (fit : Fits e p (L.length+1)) (small : bound e.N (L++j::R)) (l : i<e.N)
    (cells : Block x.a p (L++j::R)) (none : ∀ k∈L, e.lit i k=false) (hit : e.lit i j=true)
    (row : x.r 0=i) (cp : x.r 16=p) (one : x.r 14=1) (zero : x.r 22=0) :
    ∃ y, Run e search x y (L.length*5+6) ∧ Found x y (p+L.length+1) j := by
  induction L generalizing x p with
  | nil =>
    obtain ⟨y,g,h,f⟩ := step (e:=e) (p:=p) (x:=x) (j:=j)
      (by unfold Scope.valid;unfold Fits at fit;omega) cells.1 l
      (small _ List.mem_cons_self) row cp zero
    have u : y.r 14=1 := (h.fixed _ (by decide) (by decide) (by decide)).trans one
    rw [hit] at f
    exact ⟨y,.again (by omega) g (.stop (by simp [u,f])),h⟩
  | cons k L ih =>
    rw [List.length_cons] at fit
    unfold Fits at fit
    obtain ⟨y,g,h,f⟩ := step (e:=e) (p:=p) (x:=x) (j:=k)
      (by unfold Scope.valid;omega) cells.1 l (small _ List.mem_cons_self) row cp zero
    rw [none _ List.mem_cons_self] at f
    obtain ⟨z,r,v⟩ := ih (p:=p+1) (x:=y) (by unfold Fits;omega)
      (PeelArray.bound.tail (i:=k) small) (by rw [h.data];exact cells.2)
      (fun _ hm => none _ (List.mem_cons_of_mem _ hm))
      ((h.fixed _ (by decide) (by decide) (by decide)).trans row) h.atC
      ((h.fixed _ (by decide) (by decide) (by decide)).trans one) f
    rw [List.length_cons]
    exact ⟨z,(Run.again (by omega) g r).mono (by omega),v.data.trans h.data,
      fun _ a b c => (v.fixed _ a b c).trans (h.fixed _ a b c),by rw [v.atC];omega,v.col⟩

theorem run (fit : Fits e p (L.length+1)) (small : bound e.N (L++j::R)) (l : i<e.N)
    (cells : Block x.a p (L++j::R)) (none : ∀ k∈L, e.lit i k=false) (hit : e.lit i j=true)
    (row : x.r 0=i) (cp : x.r 4=p) (one : x.r 14=1) :
    ∃ y, Run e find x y (L.length*5+9) ∧ Found x y (p+L.length) j := by
  let a := x.set 16 (x.r 4)
  let b := a.set 22 0
  obtain ⟨y,g,h⟩ := go (x:=b) fit small l cells none hit row cp one rfl
  let z := y.set 16 (y.r 16-1)
  refine ⟨z,((Run.mov e x 16 4).seq ((Run.set e a 22 0).seq (g.seq (Run.dec e y 16)))).mono
    (by omega),h.data,?_,by simp [z,h.atC],h.col⟩
  intro k w v u
  simp [z,h.fixed _ w v u,b,a,v,u]

#print axioms go
#print axioms run
end PeelFindCol
