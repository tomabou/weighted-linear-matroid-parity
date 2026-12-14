import BoardWake
/-! A normal discovery, in either orientation, preserves all live-desk
conditions. No independent gate-separation or clock perturbation is needed. -/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityCode ParityPrice ParityGuard ParityPriceRead ForestChain
variable {F P : Type} [Field F] [IntModule P] [LE P] {sc : Scalars P}
  {a : Desk F P} {p : Roster} {x y k i j r : Nat}
namespace Discovery
variable (v : a.LiveState sc) (e : a.Discovery x y)
  (b : a.Resting sc p (a.s.g.block y)) (m : p.site y)
include v e

theorem branch (si : (a.s.wake p x y).g.role i = .plus)
    (pr : (a.s.wake p x y).prev (a.s.g.block i) = some r) :
    a.s.g.role r = .plus ∧ Touch a.shelf.M r ((a.s.wake p x y).gate (a.s.g.block i)) := by
  by_cases eq : a.s.g.block i = a.s.g.block y
  · have same : x = r := by simpa [Book.wake,eq] using pr
    subst r; exact ⟨e.send,by simpa [Book.wake,eq] using e.edge⟩
  obtain ⟨send,_,prev,gate,_⟩ := off (p:=p) (x:=x) eq
  rw [send] at si
  rw [prev] at pr
  rw [gate]
  exact ⟨(v.book.parent _ _ si pr).1,v.links _ _ si pr⟩

include b m in
theorem certified : (a.s.wake p x y).Catalogue sc := by
  constructor
  · intro i si
    change (a.s.wake p x y).Card sc (a.s.g.block i)
    by_cases eq : a.s.g.block i = a.s.g.block y
    · rw [eq]; exact e.newCard b m
    have outside := off (p:=p) (x:=x) eq
    rw [outside.1] at si
    exact outsideCard eq (v.book.card _ si)
  intro i r si pr
  have sr := (e.branch v si pr).1
  refine ⟨e.keep v p sr,?_⟩
  change (a.s.wake p x y).prev (a.s.g.block i) = some r at pr
  change (a.s.wake p x y).depth (a.s.g.block r) < (a.s.wake p x y).depth (a.s.g.block i) ∧
    (a.s.wake p x y).g.role ((a.s.wake p x y).gate (a.s.g.block i)) ≠ .plus ∧
    a.s.g.h r + a.s.g.h ((a.s.wake p x y).gate (a.s.g.block i)) = 0
  rw [(off (p:=p) (x:=x) (e.separate v sr)).2.2.2.2]
  by_cases eq : a.s.g.block i = a.s.g.block y
  · have same : x = r := by simpa [Book.wake,eq] using pr
    subst r
    have gate : (a.s.wake p x y).gate (a.s.g.block i) = y := by simp [Book.wake,eq]
    have depth : (a.s.wake p x y).depth (a.s.g.block i) = a.s.depth (a.s.g.block x)+1 := by
      simp [Book.wake,eq]
    rw [gate,depth]
    refine ⟨Nat.lt_succ_self _,?_,e.tight⟩
    rw [ne_eq,(inside (a:=a) (y:=y) (i:=y) rfl).1]
    unfold Roster.send
    split
    · rename_i sy; rw [sy]; exact b.apart
    exact ‹_›
  obtain ⟨send,_,prev,gate,depth⟩ := off (p:=p) (x:=x) eq
  rw [send] at si
  rw [prev] at pr
  have receiver := (v.book.entrance si pr).2
  have dg : a.s.g.block (a.s.gate (a.s.g.block i)) ≠ a.s.g.block y := by rw [receiver]; exact eq
  rw [depth,gate,(off (p:=p) (x:=x) dg).1]
  exact (v.book.parent _ _ si pr).2

omit e v [Field F] in
theorem witness (b : a.Resting sc p (a.s.g.block y)) :
    ∃ j, (a.s.wake p x y).g.role j = .plus ∧ a.s.g.block j = a.s.g.block y := by
  obtain ⟨i,m⟩ := b.active
  obtain ⟨j,h⟩ : ∃ j, p.send y j := by
    by_cases fw : y = p.stem
    · exact ⟨_,by rw [Roster.send,ite_eq_left fw]; exact m⟩
    exact ⟨p.stem,by rw [Roster.send,ite_eq_right fw]⟩
  have eq := (b.live j (Roster.visible h)).2
  exact ⟨j,(inside eq).1.mpr h,eq⟩

include b in
theorem carried : (a.wake p x y).unrestricted ∧ (a.wake p x y).marked ∧
    (a.wake p x y).neutral := by
  refine ⟨?_,?_,?_⟩
  · intro i m
    change (a.s.wake p x y).candidate i = true at m
    by_cases eq : a.s.g.block i = a.s.g.block y
    · exact (b.live i ((inside eq).2.1.mp m)).1
    rw [(off (p:=p) (x:=x) eq).2.1] at m
    exact v.bound _ m
  · intro i m
    change (a.s.wake p x y).candidate i = true at m
    by_cases eq : a.s.g.block i = a.s.g.block y
    · obtain ⟨j,plus,same⟩ := witness (x:=x) b
      exact ⟨j,plus,same.trans eq.symm⟩
    rw [(off (p:=p) (x:=x) eq).2.1] at m
    obtain ⟨j,plus,same⟩ := v.active i m
    exact ⟨j,e.keep v p plus,same⟩
  intro i mi idle j sj eq
  change (a.s.wake p x y).g.role i = .idle at idle
  change (a.s.wake p x y).g.role j = .plus at sj
  change a.s.g.block j = a.s.g.block i at eq
  have away : a.s.g.block i ≠ a.s.g.block y := fun same => (inside same).2.2 idle
  have next : a.s.g.block j ≠ a.s.g.block y := by rw [eq]; exact away
  rw [(off (p:=p) (x:=x) away).1] at idle
  rw [(off (p:=p) (x:=x) next).1] at sj
  exact v.idle _ mi idle _ sj eq

end Discovery

theorem LiveState.wake (v : a.LiveState sc) (calm : a.s.Calm a.shelf.M)
    (e : a.Discovery x y) (b : a.Resting sc p (a.s.g.block y)) (m : p.site y) :
    (a.wake p x y).LiveState sc := by
  obtain ⟨bound,active,idle⟩ := e.carried v b
  exact {
    sparse := v.sparse
    book := e.certified v b m
    links := fun _ _ si pr => (e.branch v si pr).2
    bound := bound
    protect := Book.Protected.discovery calm rfl rfl (fun _ _ si pr => (e.branch v si pr).1)
    dual := v.dual
    active := active
    idle := idle
  }

#print axioms Discovery.certified
#print axioms LiveState.wake
end ForestLine.Executable.Desk
