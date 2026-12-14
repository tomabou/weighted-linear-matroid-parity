import PeelArray
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Stable in-place removal: only the suffix after the selected
position is moved. It is safe when the selected position is last. -/
namespace PeelShift
open PeelCode PeelArray
variable {e : Scope} {x : State} {p v i j : Nat} {L R : List Nat}

def step : Cmd := .atom (.get 21 19) ;;ₘ .atom (.save 18 21) ;;ₘ
  .atom (.inc 18) ;;ₘ .atom (.inc 19)
def loop := Cmd.loop 19 20 step
def shift (atPos limit : Nat) := .atom (.mov 18 atPos) ;;ₘ .atom (.mov 19 atPos) ;;ₘ
  .atom (.inc 19) ;;ₘ .atom (.mov 20 limit) ;;ₘ loop ;;ₘ .atom (.dec limit)

theorem suffix (fits : Fits e p (1+R.length)) (data : Block x.a (p+1) R)
    (w : x.r 18=p) (r : x.r 19=p+1) (stop : x.r 20=p+1+R.length) :
    ∃ y, Run e loop x y (R.length*6+1) ∧ Low x y 18 ∧
      Outside x.a y.a p (p+R.length) ∧ Block y.a p R := by
  induction R generalizing x p with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at stop
    exact ⟨x,.stop (by omega),Low.refl _ _,Outside.refl _ _ _,trivial⟩
  | cons a R ih =>
    rw [List.length_cons] at fits stop
    unfold Fits at fits
    let u := x.set 21 (x.a (x.r 19))
    let z := u.store (u.r 18) (u.r 21)
    let y := (z.set 18 (z.r 18+1)).set 19 (z.r 19+1)
    have run : Run e step x y 4 :=
      (Run.get x 21 19 (by unfold Scope.valid;omega)).seq
        ((Run.save u 18 21 (by simp [Scope.valid,u];omega)).seq
          ((Run.inc e z 18).seq (Run.inc e _ 19)))
    have lo : Low x y 18 := by
      intro k hk
      simp [y,z,u,show k≠21 by omega,show k≠19 by omega,show k≠18 by omega]
    have eq : y.a=(x.store p a).a := by
      have h := data.1
      simp [y,z,u,r,w,h];rfl
    have out : Outside x.a y.a p (p+1) := by rw [eq];exact Outside.one x p a
    have nxt : Block y.a (p+1+1) R := data.2.stable out (.inr (by omega))
    obtain ⟨f,g,l,m,v⟩ := ih (p:=p+1) (x:=y) (by unfold Fits;omega) nxt
      (by simp [y,z,u,w]) (by simp [y,z,u,r]) (by simp [y,z,u,stop];omega)
    have same : f.a p=a := by rw [m p (by omega),eq];simp
    rw [List.length_cons,show p+(R.length+1)=p+1+R.length by omega]
    exact ⟨f,(Run.again (by omega) run g).mono (by omega),lo.trans l,
      out.trans m (by omega) (by omega),same,v⟩

structure Moved (x y : State) (limit p n : Nat) : Prop where
  copy : ∀ k, k<18 → k≠limit → y.r k=x.r k
  endAt : y.r limit=x.r limit-1
  outer : Outside x.a y.a p (p+n)

theorem run (ia : i<18) (jb : j<18)
    (fits : Fits e p (L.length+1+R.length))
    (data : Block x.a p (L++v::R)) (pos : x.r i=p+L.length)
    (stop : x.r j=p+L.length+1+R.length) :
    ∃ y, Run e (shift i j) x y (R.length*6+6) ∧ Moved x y j p (L.length+1+R.length) ∧
      Block y.a p (L++R) := by
  let u := x.set 18 (x.r i)
  let z := u.set 19 (u.r i)
  let w := z.set 19 (z.r 19+1)
  let y := w.set 20 (w.r j)
  have lo : Low x y 18 := by
    intro k hk
    simp [y,w,z,u,show k≠18 by omega,show k≠19 by omega,show k≠20 by omega]
  have dst : y.r 18=p+L.length := by simp [y,w,z,u,pos]
  have src : y.r 19=p+L.length+1 := by simp [y,w,z,u,show i≠18 by omega,pos]
  obtain ⟨a,_,c⟩ := data.cut
  have fit : Fits e (p+L.length) (1+R.length) := by unfold Fits at *;omega
  obtain ⟨f,g,h,m,v⟩ := suffix fit (x:=y) c dst src (by simp [y,w,z,u,show j≠18 by omega,show j≠19 by omega,stop])
  let out := f.set j (f.r j-1)
  have pre : Block f.a p L := a.stable m (.inl (Nat.le_refl _))
  refine ⟨out,?_,⟨?_,?_,m.sub (by omega) (by omega)⟩,pre.join v⟩
  · exact ((Run.mov e x 18 i).seq ((Run.mov e u 19 i).seq ((Run.inc e z 19).seq
      ((Run.mov e w 20 j).seq (g.seq (Run.dec e f j)))))).mono (by omega)
  · intro k hk ne
    simp [out,ne,(lo.trans h) k hk]
  simp [out,(lo.trans h) j jb]

#print axioms suffix
#print axioms run
end PeelShift
