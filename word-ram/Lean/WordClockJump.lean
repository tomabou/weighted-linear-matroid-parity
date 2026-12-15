import FiveScanTree
namespace WordClockJump
set_option maxHeartbeats 2600000

variable {xs:List Nat} {f J:Nat→Nat} {i p q k b stop:Nat}

def active (xs:List Nat) (f:Nat→Nat) (k stop p:Nat) :=
  ((xs.take stop).drop p).filter (fun i=>decide (f i ≠ k))

structure Link (xs:List Nat) (f:Nat→Nat) (k p q:Nat) : Prop where
  order:p≤q
  bound:q≤xs.length
  clear:∀i,xs[q]?=some i→f i≠k
  skip:∀stop,active xs f k stop p=active xs f k stop q

theorem out (past:stop≤p) : active xs f k stop p=[]:=by
  simp [active,List.drop_eq_nil_of_le (show (xs.take stop).length≤p from by
    rw [List.length_take];omega)]

theorem ends (h:p=xs.length) : Link xs f k p p :=
  ⟨Nat.le_refl _,Nat.le_of_eq h,by simp [h],fun _=>rfl⟩

theorem head (a:xs[p]?=some i) (m:p<stop) :
    active xs f k stop p=if f i=k then active xs f k stop (p+1)
      else i::active xs f k stop (p+1) := by
  have z:(xs.take stop)[p]?=some i:=by rw [List.getElem?_take,ite_eq_left m,a]
  have v: p<(xs.take stop).length:=(List.getElem?_eq_some_iff.mp z).choose
  have e:=List.drop_eq_getElem_cons v
  rw [List.getElem?_eq_getElem v,Option.some.injEq] at z
  rw [z] at e
  unfold active
  rw [e,List.filter_cons]
  split <;> simp_all

theorem aim (hit:xs[p]?=some i) (ne:f i≠k) :
    Link xs f k p p := by
  refine ⟨Nat.le_refl _,Nat.le_of_lt (List.getElem?_eq_some_iff.mp hit).choose,?_,fun _=>rfl⟩
  intro a h
  rw [hit,Option.some.injEq] at h
  exact h ▸ ne

theorem back (hit:xs[p]?=some i) (eq:f i=k) (next:Link xs f k (p+1) q) :
    Link xs f k p q := by
  refine ⟨Nat.le_trans (by omega) next.order,next.bound,next.clear,?_⟩
  intro stop
  by_cases h:p<stop
  · rw [head hit h,ite_eq_left eq,next.skip]
  have := next.order
  rw [out (by omega),out (by omega)]

def Good (xs:List Nat) (f J:Nat→Nat) : Prop :=
  ∀ p i,xs[p]?=some i → Link xs f (f i) p (J p)

/-- One backwards pass. Each cell uses the previously computed jump
and two neighbouring keys; the dummy sentinel is never read. -/
def compile (xs:List Nat) (f:Nat→Nat) : Nat→List Nat
  | 0=>[]
  | d+1=>
    let p:=xs.length-(d+1)
    let tail:=compile xs f d
    let j:=if (xs[p+1]?).map f=(xs[p]?).map f then tail.headD (p+1) else p+1
    j::tail

theorem construct (xs:List Nat) (f:Nat→Nat) (d:Nat) (len:d≤xs.length) :
    (compile xs f d).length=d ∧
    ∀ z i,xs[xs.length-d+z]?=some i →
      Link xs f (f i) (xs.length-d+z) ((compile xs f d)[z]?.getD xs.length) := by
  induction d with
  | zero=>simp [compile]
  | succ d ih=>
    obtain ⟨l,h⟩:=ih (by omega)
    let p:=xs.length-(d+1)
    have e:p+1=xs.length-d:=by unfold p;omega
    rw [compile]
    exact ⟨by simp [l],by
      intro z i hit
      cases z with
      | succ z=>
        rw [List.getElem?_cons_succ]
        rw [show xs.length-(d+1)+(z+1)=xs.length-d+z by omega] at hit ⊢
        exact h z i hit
      | zero=>
        simp only [Nat.add_zero] at hit ⊢
        rw [List.getElem?_cons_zero,Option.getD_some,hit]
        refine back hit rfl ?_
        change Link xs f (f i) (p+1) (if (xs[p+1]?).map f=(some i).map f then
          (compile xs f d).headD (p+1) else p+1)
        cases a:xs[p+1]? with
        | none=>
          have j:=List.getElem?_eq_none_iff.mp a
          simp only [Option.map_none,Option.map_some,reduceCtorEq,ite_false]
          apply ends;omega
        | some v=>
          simp only [Option.map_some,Option.some.injEq]
          split
          next same=>
            have u:=h 0 v (by rw [Nat.add_zero,←e];exact a)
            rw [Nat.add_zero,←e,same] at u
            have positive : 0<d:=by have:=(List.getElem?_eq_some_iff.mp a).choose;omega
            cases t:compile xs f d with
            | nil => rw [t,List.length_nil] at l;omega
            | cons j js=>rw [t] at u;exact u
          next ne=>exact aim a ne⟩

def jumps (xs:List Nat) (f:Nat→Nat) (p:Nat) := (compile xs f xs.length)[p]?.getD xs.length

theorem installed (xs:List Nat) (f:Nat→Nat) : Good xs f (jumps xs f) := by
  intro p i h
  simpa [jumps] using (construct xs f _ (Nat.le_refl _)).2 p i (by simpa using h)

#print axioms installed
end WordClockJump
