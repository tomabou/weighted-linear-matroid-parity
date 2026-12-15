import PeelCount
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The initial pass reads every active row by column support bit exactly
once. It serializes counts in the third scratch interval. -/
namespace PeelInit
open PeelCode PeelArray PeelCount
variable {e : Scope} {x : State} {p q d : Nat} {S T : List Nat}

def step : Cmd := .atom (.get 0 10) ;;ₘ count ;;ₘ .atom (.save 9 13) ;;ₘ
  .atom (.inc 9) ;;ₘ .atom (.inc 10)
def loop := Cmd.loop 10 3 step
def cmd : Cmd := .atom (.mov 8 5) ;;ₘ .atom (.mov 9 5) ;;ₘ .atom (.mov 10 2) ;;ₘ
  loop ;;ₘ .atom (.mov 6 9) ;;ₘ .atom (.mov 7 9) ;;ₘ .atom (.set 14 1)
def units (k l : Nat) := k*(l*5+9)+7

structure Filled (e : Scope) (x y : State) (S T : List Nat) (d : Nat) : Prop where
  fixed : ∀ k, 2≤k → k≤8 → y.r k=x.r k
  top : y.r 9=d+S.length
  data : Block y.a d (degrees e S T)
  outside : Outside x.a y.a d (d+S.length)

set_option maxHeartbeats 800000 in
theorem go (fr : Fits e p S.length) (fc : Fits e q T.length) (fd : Fits e d S.length)
    (rlo : p+S.length≤d) (clo : q+T.length≤d)
    (sr : bound e.N S) (sc : bound e.N T)
    (rows : Block x.a p S) (cols : Block x.a q T)
    (rp : x.r 10=p) (rr : x.r 3=p+S.length) (cp : x.r 4=q) (cc : x.r 5=q+T.length)
    (dp : x.r 9=d) :
    ∃ y, Run e loop x y (S.length*(T.length*5+9)+1) ∧ Filled e x y S T d := by
  induction S generalizing x p d with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at rr
    exact ⟨x,Run.mono (.stop (by omega)) (by simp),fun _ _ _ => rfl,dp,trivial,Outside.refl _ _ _⟩
  | cons i S ih =>
    rw [List.length_cons] at fr fd rr rlo
    unfold Fits at fr fd
    let a := x.set 0 (x.a (x.r 10))
    have row : a.r 0=i := by simp [a,rp,rows.1]
    obtain ⟨z,g,h⟩ := PeelCount.run (x:=a) fc sc cols row (sr _ List.mem_cons_self) cp cc
    have f (k : Nat) (hk : 2≤k) (lt : k≤10) : z.r k=x.r k := by
      rw [h.fixed _ (by omega) (by omega) (by omega)];simp [a,show k≠0 by omega]
    have atD : z.r 9=d := (f 9 (by decide) (by decide)).trans dp
    let u := z.store (z.r 9) (z.r 13)
    let v := u.set 9 (u.r 9+1)
    let y := v.set 10 (v.r 10+1)
    have run : Run e step x y (T.length*5+7) := by
      exact ((Run.get x 0 10 (by unfold Scope.valid;omega)).seq
        (g.seq ((Run.save z 9 13 (by unfold Scope.valid;omega)).seq
          ((Run.inc e u 9).seq (Run.inc e v 10))))).mono (by omega)
    have fixed (k : Nat) (hl : 2≤k) (hk : k≤8) : y.r k=x.r k := by
      simp [y,v,u,show k≠9 by omega,show k≠10 by omega,f k hl (by omega)]
    have m : Outside x.a y.a d (d+1) := by
      intro k hk;simp [y,v,u,atD,show k≠d by omega,h.data,a]
    have here : y.a d=degree e i T := by simp [y,v,u,h.total,atD]
    have nd : y.r 9=d+1 := by simp [y,v,u,atD]
    have np : y.r 10=p+1 := by simp [y,v,u,f 10 (by decide) (by decide),rp]
    obtain ⟨b,r,k⟩ := ih (p:=p+1) (d:=d+1) (x:=y)
      (by unfold Fits;omega) (by unfold Fits;omega) (by omega) (by omega)
      sr.tail (rows.2.stable m (.inl (by omega))) (cols.stable m (.inl (by omega)))
      np (by rw [fixed _ (by decide) (by decide)];omega)
      ((fixed _ (by decide) (by decide)).trans cp) ((fixed _ (by decide) (by decide)).trans cc) nd
    rw [List.length_cons,Nat.succ_mul]
    refine ⟨b,(Run.again (by omega) run r).mono (by omega),
      fun _ l w => (k.fixed _ l w).trans (fixed _ l w),by rw [k.top,List.length_cons];omega,?_,?_⟩
    · exact ⟨(k.outside _ (by omega)).trans here,k.data⟩
    rw [List.length_cons,show d+(S.length+1)=d+1+S.length by omega]
    exact m.trans k.outside (by omega) (by omega)

structure Ready (e : Scope) (y : State) (S T : List Nat) (p q d : Nat) : Prop where
  r0 : y.r 2=p
  r1 : y.r 3=p+S.length
  c0 : y.r 4=q
  c1 : y.r 5=q+T.length
  first : y.r 6=d+S.length
  next : y.r 7=d+S.length
  d0 : y.r 8=d
  d1 : y.r 9=d+S.length
  one : y.r 14=1
  rows : Block y.a p S
  cols : Block y.a q T
  counts : Block y.a d (degrees e S T)

theorem run (fr : Fits e p S.length) (fc : Fits e q T.length) (fd : Fits e d S.length)
    (rlo : p+S.length≤d) (clo : q+T.length=d) (sr : bound e.N S) (sc : bound e.N T)
    (rows : Block x.a p S) (cols : Block x.a q T)
    (rp : x.r 2=p) (rr : x.r 3=p+S.length) (cp : x.r 4=q) (cc : x.r 5=q+T.length) :
    ∃ y, Run e cmd x y (units S.length T.length) ∧ Ready e y S T p q d := by
  let a := x.set 8 (x.r 5)
  let b := a.set 9 (a.r 5)
  let z := b.set 10 (b.r 2)
  obtain ⟨y,g,h⟩ := go (x:=z) fr fc fd rlo (Nat.le_of_eq clo) sr sc rows cols rp rr cp cc (cc.trans clo)
  let m := y.set 6 (y.r 9)
  let v := m.set 7 (m.r 9)
  let u := v.set 14 1
  have out : Run e cmd x u (units S.length T.length) := by
    exact ((Run.mov e x 8 5).seq ((Run.mov e a 9 5).seq ((Run.mov e b 10 2).seq
      (g.seq ((Run.mov e y 6 9).seq ((Run.mov e m 7 9).seq (Run.set e v 14 1))))))).mono
        (by unfold units;omega)
  exact ⟨u,out,(h.fixed _ (by decide) (by decide)).trans rp,(h.fixed _ (by decide) (by decide)).trans rr,
    (h.fixed _ (by decide) (by decide)).trans cp,(h.fixed _ (by decide) (by decide)).trans cc,
    h.top,h.top,(h.fixed 8 (by decide) (by decide)).trans (cc.trans clo),h.top,rfl,
    rows.stable h.outside (.inl rlo),cols.stable h.outside (.inl (Nat.le_of_eq clo)),h.data⟩

#print axioms go
#print axioms run
end PeelInit
