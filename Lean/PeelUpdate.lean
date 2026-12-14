import PeelCount
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Reuse all old counts: query one deleted column, including the row
about to be removed, and subtract one exactly on its support. -/
namespace PeelUpdate
open PeelCode PeelArray PeelCount
variable {e : Scope} {x : State} {p d i j : Nat} {S T : List Nat}

def step : Cmd := .atom (.get 0 10) ;;ₘ .atom (.get 13 12) ;;ₘ .probe false 13 ;;ₘ
  .atom (.save 12 13) ;;ₘ .atom (.inc 12) ;;ₘ .atom (.inc 10)
def loop := Cmd.loop 10 3 step
def cmd : Cmd := .atom (.mov 10 2) ;;ₘ .atom (.mov 12 8) ;;ₘ loop

theorem erased (e : Scope) (i : Nat) (h : j∈T) :
    degree e i (T.erase j)=degree e i T-(e.lit i j).toNat := by
  have perm := (List.perm_cons_erase h).filter (e.lit i)
  have eq : degree e i T=degree e i (j::T.erase j) := perm.length_eq
  rw [eq,cons];omega

structure After (e : Scope) (x y : State) (S T : List Nat) (j d : Nat) : Prop where
  fixed : ∀ k, k≠0 → k≠10 → k≠12 → k≠13 → y.r k=x.r k
  data : Block y.a d (degrees e S (T.erase j))
  outside : Outside x.a y.a d (d+S.length)

set_option maxHeartbeats 1000000 in
theorem go (fr : Fits e p S.length) (fd : Fits e d S.length)
    (low : p+S.length≤d) (sr : bound e.N S) (sc : j<e.N) (mem : j∈T)
    (rows : Block x.a p S) (data : Block x.a d (degrees e S T))
    (rp : x.r 10=p) (rr : x.r 3=p+S.length) (cp : x.r 1=j) (dp : x.r 12=d) :
    ∃ y, Run e loop x y (S.length*8+1) ∧ After e x y S T j d := by
  induction S generalizing x p d with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at rr
    exact ⟨x,.stop (by omega),fun _ _ _ _ _ => rfl,trivial,Outside.refl _ _ _⟩
  | cons i S ih =>
    rw [List.length_cons] at fr fd rr low
    unfold Fits at fr fd
    let a := x.set 0 (x.a (x.r 10))
    let b := a.set 13 (a.a (a.r 12))
    let z := tested e b false 13
    have first : x.a d=degree e i T := data.1
    have row : b.r 0=i := by simp [b,a,rp,rows.1]
    have col : b.r 1=j := cp
    have atD : z.r 12=d := by simp [z,b,a,changed,dp]
    have total : z.r 13=degree e i (T.erase j) := by
      rw [erased _ _ mem]
      simp [z,b,a,changed,rp,rows.1,dp,first,cp]
    let u := z.store (z.r 12) (z.r 13)
    let v := u.set 12 (u.r 12+1)
    let y := v.set 10 (v.r 10+1)
    have run : Run e step x y 6 :=
      (Run.get x 0 10 (by unfold Scope.valid;omega)).seq
        ((Run.get a 13 12 (by simp [Scope.valid,a,dp];omega)).seq
          ((Run.probe b false 13 (by rw [row];exact sr _ List.mem_cons_self) (by rw [col];exact sc)).seq
            ((Run.save z 12 13 (by unfold Scope.valid;omega)).seq
              ((Run.inc e u 12).seq (Run.inc e v 10)))))
    have fixed (k : Nat) (hl : k≠0) (hk : k≠10) (hl' : k≠12) (hk' : k≠13) : y.r k=x.r k := by
      simp [y,v,u,z,changed,b,a,hl,hk,hl',hk']
    have m : Outside x.a y.a d (d+1) := by
      intro k hk
      have eq : z.a=x.a := by simp [z,b,a]
      simp [y,v,u,atD,show k≠d by omega,eq]
    have here : y.a d=degree e i (T.erase j) := by simp [y,v,u,total,atD]
    have nd : y.r 12=d+1 := by simp [y,v,u,atD]
    have np : y.r 10=p+1 := by simp [y,v,u,z,changed,b,a,rp]
    have tail : Block x.a (d+1) (degrees e S T) := data.2
    obtain ⟨f,g,h⟩ := ih (p:=p+1) (d:=d+1) (x:=y)
      (by unfold Fits;omega) (by unfold Fits;omega) (by omega) sr.tail
      (rows.2.stable m (.inl (by omega))) (tail.stable m (.inr (by omega)))
      np (by rw [fixed _ (by decide) (by decide) (by decide) (by decide)];omega)
      ((fixed _ (by decide) (by decide) (by decide) (by decide)).trans cp) nd
    rw [List.length_cons]
    refine ⟨f,(Run.again (by omega) run g).mono (by omega),
      fun _ l w v t => (h.fixed _ l w v t).trans (fixed _ l w v t),?_,?_⟩
    · exact ⟨(h.outside _ (by omega)).trans here,h.data⟩
    rw [List.length_cons,show d+(S.length+1)=d+1+S.length by omega]
    exact m.trans h.outside (by omega) (by omega)

theorem run (fr : Fits e p S.length) (fd : Fits e d S.length)
    (low : p+S.length≤d) (sr : bound e.N S) (sc : j<e.N) (mem : j∈T)
    (rows : Block x.a p S) (data : Block x.a d (degrees e S T))
    (rp : x.r 2=p) (rr : x.r 3=p+S.length) (cp : x.r 1=j) (dp : x.r 8=d) :
    ∃ y, Run e cmd x y (S.length*8+3) ∧ After e x y S T j d := by
  let a := x.set 10 (x.r 2)
  let z := a.set 12 (a.r 8)
  obtain ⟨y,g,h⟩ := go (x:=z) fr fd low sr sc mem rows data rp rr cp dp
  refine ⟨y,((Run.mov e x 10 2).seq ((Run.mov e a 12 8).seq g)).mono (by omega),
    ?_,h.data,h.outside⟩
  intro k u v w l
  rw [h.fixed _ u v w l];simp [z,a,v,w]

#print axioms erased
#print axioms go
#print axioms run
end PeelUpdate
