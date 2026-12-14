import ParityTermination
import ParitySenderReal
import ParityConnectPad

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
The single arm after an empty scan, as needed for progress. Removing the
last outlet leaves a unique tight matching. The exclusion at the front
uses actual parent pointers and the absence of a second sender edge.
-/
namespace ParityTerminationArm
open ParitySenderTrack ParitySenderPair ParityUnits ParityGuard ParityBR ParityBRUnique
  ParityLayout ParityDefect
variable {V K L P : Type} {g : Frame V K P} {u : Units g L}
  {G : Graph V} {v z x i j : V} {a : K} {as : List V}
  {A : Atlas u G}

theorem endpoint (A : Atlas u G) (l : Way u v as x) : x ∈ arm A v as := by
  induction l with
  | last s => exact List.mem_append_left _ (A.output _ s).1
  | next _ _ _ ih =>
    rw [arm,tail_step]
    exact List.mem_append_right _ (List.mem_append_right _ ih)

theorem left (l : Way u v as x) (d : Local A) :
    Port G (arm A v as) (A.J v) v := by
  apply transport d (d.out v (start l))
  intro i hi j hj eq
  apply (List.mem_append.mp hj).resolve_right
  intro tj
  have lt := deeper A l tj
  rw [←eq,((A.output _ (start l)).2 _ hi).1] at lt
  omega

theorem right (sz : g.role z = .plus) (e : u.prev (g.block z) = some v)
    (t : Way u z as x) (d : Local A) :
    Port G (arm A v (z::as)) (A.I z) (A.gate z) ∧
      OneCut G (arm A v (z::as)) (A.I z) := by
  have eq (i : V) (hi : i ∈ A.I z) (j : V) (hj : j ∈ arm A v (z::as))
      (h : g.block i = g.block j) : j ∈ A.I z ++ A.J z := by
    have f := h.symm.trans ((A.input z v sz e).2.2 _ hi).1
    rw [arm,tail_step,arm] at hj
    rcases List.mem_append.mp hj with lh|rh
    · have eq := f.symm.trans ((A.output _ (u.parent _ _ sz e).1).2 j lh).1
      have lt := (u.parent _ _ sz e).2
      rw [eq] at lt; omega
    rw [←List.append_assoc] at rh
    apply (List.mem_append.mp rh).resolve_right
    intro ht
    have := deeper A t ht
    rw [f] at this; omega
  obtain ⟨port,small⟩ := d.ins z v sz e
  refine ⟨transport d port eq,?_⟩
  rcases small with one|⟨c,hc,loc⟩
  · exact .inl one
  have m := (A.input z v sz e).1
  have cg := (loc _ (List.mem_append.mpr (.inl m))).mpr m
  exact .inr ⟨c,hc,fun j hj => ⟨fun cj =>
    (loc j (eq _ m j hj (d.confined _ hc _ j cg cj))).mp cj,
    fun h => (loc j (List.mem_append.mpr (.inl h))).mpr h⟩⟩

variable [DecidableEq K]

theorem chain (l : Way u v as x) (o : Root u (g.block v) a)
    (d : Local A) (miss : ∀ i j, Strong g i j → ¬ G.edge i j) :
    Unique G (holes (arm A v as) x) := by
  induction l with
  | last s => simpa [arm,tail] using (d.out _ s).child.unique
  | @next v z as x sz e t ih =>
    let l := Way.next sz e t
    have sv := start l
    have gate := A.input z v sz e
    have hx := endpoint A t
    have nd := distinct l d
    rw [arm,tail_step] at nd
    obtain ⟨_,n₂,separate⟩ := List.nodup_append.mp nd
    have sep := (List.nodup_append.mp n₂).2.2
    let W := arm A v (z::as)
    have lh : A.J v ⊆ W := List.subset_append_left _ _
    have rh : A.I z ⊆ W := by
      intro i hi
      rw [show W = A.J v ++ (A.I z ++ arm A z as) from by simp [W,arm,tail_step]]
      exact List.mem_append_right _ (List.mem_append_left _ hi)
    have mem (i : V) : holes W x i ↔ i ∈ A.J v ∨ i ∈ A.I z ∨ holes (arm A z as) x i := by
      have n₁ : x ∉ A.J v := fun k => separate _ k _ (List.mem_append_right _ hx) rfl
      have n₂ : x ∉ A.I z := fun k => sep _ k _ hx rfl
      simp only [holes,W,arm,tail_step,List.mem_append]
      grind
    obtain ⟨port,sm⟩ := right sz e t d
    apply extend (v:=v) (s:=A.gate z) (J:=A.J v) (I:=A.I z) (W:=W)
      (ok:=fun i => i = v) (ok':=fun i => i = A.gate z) _ (ih (.up e o))
    refine ⟨⟨fun _ h => h.1,mem,?_,?_,?_⟩,
      block (left l d) lh (A.output _ sv).1,block port rh gate.1,
      .inl sm,gate.2.1,A.rev _ _ gate.2.1,?_⟩
    · exact fun i h j => separate i h _ (List.mem_append_left _ j) rfl
    · exact fun i h j => separate i j _ (List.mem_append_right _ h.1) rfl
    · exact fun i h j => sep i j _ h.1 rfl
    · intro i hi j hj nj edge
      have tailJ := (List.mem_append.mp hj.1).resolve_left nj
      obtain ⟨bi,send⟩ := (A.output v sv).2 i hi
      have deeperJ := deeper A l tailJ
      have ne : g.block i ≠ g.block j := by rw [bi]; intro eq; rw [eq] at deeperJ; omega
      have si := send _ ne edge
      rcases target A l o tailJ si ne edge with sj|⟨_,_,h⟩
      · exact False.elim (miss i j ⟨ne,si,sj⟩ edge)
      obtain ⟨he,q,qs,m,hq⟩ := h (by rw [bi])
      cases m
      exact ⟨he,fun _ => ⟨hq.symm ▸ gate.1,hq⟩⟩

theorem generated_hole (sx : g.role x = .plus) (d : Local A)
    (miss : ∀ i j, Strong g i j → ¬ G.edge i j) :
    (run A x).Nodup ∧ x ∈ run A x ∧ Unique G (holes (run A x) x) := by
  obtain ⟨h,l⟩ := generated u sx
  exact ⟨distinct l d,endpoint A l,chain l (.stop h) d miss⟩

open ParitySenderReal ParityProgressRun ParityProgressShape
variable [DecidableEq V] {ls : Pairs V} {B : List V}

/-- Every source lies in a root unit, which contains no second source. -/
structure Sources (u : Units g L) (B : List V) (ls : Pairs V) : Prop where
  rootOnly : ∀ e ∈ ls, single B e = true → u.prev (g.block e.1) = none
  separate : ∀ e ∈ ls, ∀ f ∈ ls, single B e = true → single B f = true →
    g.block e.1 = g.block f.1 → e = f

omit [DecidableEq K] in
theorem segment (sx : g.role x = .plus) (d : Real A B ls)
    (src : Sources u B ls) :
    Segment ls B (fun i => decide (i ∈ run A x)) := by
  obtain ⟨e,he,se,be,prop⟩ := fromOne sx d
  refine ⟨?_,?_,?_⟩
  · intro f hf h
    have eq := (prop f hf).mp h
    exact eq.symm ▸ se
  · intro f hf h k
    cases sf : single B f with
    | false => rfl
    | true =>
      have occ : f.1 ∈ run A x := of_decide_eq_true h
      obtain ⟨hroot,way⟩ := generated u sx
      have place := home A way (.stop hroot) occ
      have eq : g.block f.1 = root u x :=
        ParitySenderTrack.single (.stop (src.rootOnly f hf sf)) place
      have eq' := src.separate f hf e he sf se (eq.trans be.symm)
      have yes := (prop f hf).mpr eq'
      simp only [ParityDefect.single,h,k] at yes
      contradiction
  · have eq : ls.filter (single (run A x)) = [e] := by
      apply ParitySenderReal.one (d.nd.filter _)
      intro f
      rw [List.mem_filter]
      exact ⟨fun h => (prop f h.1).mp h.2,fun h => ⟨h.symm ▸ he,(prop f (h.symm ▸ he)).mpr h⟩⟩
    change (ls.filter (ParityDefect.single (run A x))).length = 1
    rw [eq]
    rfl

#print axioms endpoint
#print axioms left
#print axioms right
#print axioms chain
#print axioms generated_hole
#print axioms segment
end ParityTerminationArm
