import PeelArray
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Initial degree collection for one physical row. -/
namespace PeelCount
open PeelCode PeelArray
variable {e : Scope} {x : State} {p i : Nat} {C : List Nat}

def degree (e : Scope) (i : Nat) (C : List Nat) := (C.filter (e.lit i)).length
def degrees (e : Scope) (S T : List Nat) := S.map (fun i => degree e i T)
@[simp] theorem len (e : Scope) (S T : List Nat) : (degrees e S T).length=S.length := by
  simp [degrees]
theorem cons (e : Scope) (i j : Nat) (C : List Nat) :
    degree e i (j::C)=(e.lit i j).toNat+degree e i C := by
  cases h : e.lit i j <;> simp [degree,h,Nat.add_comm]

def step : Cmd := .atom (.get 1 11) ;;ₘ .probe true 13 ;;ₘ .atom (.inc 11)
def loop := Cmd.loop 11 5 step
def count : Cmd := .atom (.mov 11 4) ;;ₘ .atom (.set 13 0) ;;ₘ loop

structure After (x y : State) (n : Nat) : Prop where
  fixed : ∀ k, k≠1 → k≠11 → k≠13 → y.r k=x.r k
  total : y.r 13=n
  data : y.a=x.a

theorem go (fits : Fits e p C.length) (small : bound e.N C) (data : Block x.a p C)
    (row : x.r 0=i) (h : i<e.N) (cursor : x.r 11=p) (stop : x.r 5=p+C.length) :
    ∃ y, Run e loop x y (C.length*5+1) ∧ After x y (x.r 13+degree e i C) := by
  induction C generalizing p x with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at stop
    exact ⟨x,.stop (by omega),fun _ _ _ _ => rfl,rfl,rfl⟩
  | cons j C ih =>
    rw [List.length_cons] at fits stop
    unfold Fits at fits
    let u := x.set 1 (x.a (x.r 11))
    have col : u.r 1=j := by simp [u,cursor,data.1]
    let z := tested e u true 13
    let y := z.set 11 (z.r 11+1)
    have run : Run e step x y 3 :=
      (Run.get x 1 11 (by unfold Scope.valid;omega)).seq
        ((Run.probe u true 13 (by simp [u,row,h]) (by rw [col];exact small _ List.mem_cons_self)).seq
          (Run.inc e z 11))
    have fixed (k : Nat) (a : k≠1) (b : k≠11) (c : k≠13) : y.r k=x.r k := by
      simp [y,z,u,changed,a,b,c]
    have next : y.r 11=p+1 := by simp [y,z,u,changed,cursor]
    have total : y.r 13=x.r 13+(e.lit i j).toNat := by
      simp [y,z,changed,u,cursor,data.1,row]
    have outer : y.a=x.a := by simp [y,z,u]
    obtain ⟨f,g,pr⟩ := ih (p:=p+1) (x:=y) (by unfold Fits;omega) small.tail
      (by rw [outer];exact data.2) ((fixed _ (by decide) (by decide) (by decide)).trans row) next
      (by rw [fixed _ (by decide) (by decide) (by decide)];omega)
    rw [List.length_cons,cons]
    exact ⟨f,(Run.again (by omega) run g).mono (by omega),
      fun _ a b c => (pr.fixed _ a b c).trans (fixed _ a b c),
      by rw [pr.total,total,Nat.add_assoc],pr.data.trans outer⟩

theorem run (fits : Fits e p C.length) (small : bound e.N C) (data : Block x.a p C)
    (row : x.r 0=i) (h : i<e.N) (start : x.r 4=p) (stop : x.r 5=p+C.length) :
    ∃ y, Run e count x y (C.length*5+3) ∧ After x y (degree e i C) := by
  let u := x.set 11 (x.r 4)
  let z := u.set 13 0
  obtain ⟨y,g,pr⟩ := go (x:=z) fits small data row h start stop
  refine ⟨y,((Run.mov e x 11 4).seq ((Run.set e u 13 0).seq g)).mono (by omega),?_,?_,pr.data⟩
  · intro k a b c;rw [pr.fixed _ a b c];simp [z,u,b,c]
  rw [pr.total];simp [z]

#print axioms go
#print axioms run
end PeelCount
