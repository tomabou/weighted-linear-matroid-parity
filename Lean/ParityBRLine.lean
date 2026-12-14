import ParityBRPath

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Positive-cut traces and the reversed suffix of Lemma 8.5
The cut trace is odd whenever all but one of its vertices are partitioned
into real or dummy lines. This uses no matching in the tight-edge graph.
-/
namespace ParityBRLine
open ParityBR ParityBRChain ParityBRUnique ParityBRPath ParityPD
variable {V : Type} {G : Graph V} {f : Frame V}
  {W J L K B R : List V} {v x y u z : V} {c : V → Prop}

/-- In the line decomposition of a route, root is the unique singleton
(tip or source). Within a cut, a line may have its other end outside.
Every exception of either kind must coincide with the one designated
vertex. -/
structure Lines (J : List V) (root : V) (mate : V → V) : Prop where
  point : root ∈ J
  other : ∀ i ∈ J, i ≠ root → mate i ∈ J ∧ mate i ≠ root
  non : ∀ i ∈ J, i ≠ root → i ≠ mate i
  inv : ∀ i ∈ J, i ≠ root → mate (mate i) = i

def Trace (J : List V) (root : V) (mate : V → V) (c : V → Prop) :=
  ∃ d ∈ J, c d ∧ (d = root ∨ ¬ c (mate d)) ∧
    ∀ i ∈ J, c i → i = root ∨ ¬ c (mate i) → i = d

variable {root : V} {mate : V → V}
theorem odd (nd : J.Nodup) (e : Lines J root mate) (t : Trace J root mate c) :
    ∃ xs : List V, xs.Nodup ∧ xs.length % 2 = 1 ∧ ∀ i, i ∈ xs ↔ i ∈ J ∧ c i := by
  classical
  let xs := J.filter (fun i => decide (c i))
  have inside : ∀ i, i ∈ xs ↔ i ∈ J ∧ c i := fun i => by simp [xs]
  have ns : xs.Nodup := nd.filter _
  obtain ⟨d,hd,cd,bad,one⟩ := t
  have dm := (inside d).mpr ⟨hd,cd⟩
  let all : Graph V := ⟨fun _ _ => True,fun _ => False⟩
  have good : ∀ i, holes xs d i → i ∈ J ∧ c i ∧ i ≠ root ∧ c (mate i) := by
    intro i h
    obtain ⟨hi,ci⟩ := (inside i).mp h.1
    exact ⟨hi,ci,fun hr => h.2 (one i hi ci (.inl hr)),Classical.byContradiction
      (fun ne => h.2 (one i hi ci (.inr ne)))⟩
  have M : Match all (holes xs d) mate := by
    refine ⟨?_,fun i h => e.inv i (good i h).1 (good i h).2.2.1,
      fun i h => e.non i (good i h).1 (good i h).2.2.1,fun _ _ => trivial,
      fun _ h => False.elim h⟩
    intro i h
    obtain ⟨hi,ci,ne,cm⟩ := good i h
    have b := e.other i hi ne
    refine ⟨(inside _).mpr ⟨b.1,cm⟩,?_⟩
    intro eq
    rw [←eq] at bad
    exact bad.elim b.2 (fun out => out (by rw [e.inv _ hi ne]; exact ci))
  have k := even M (L:=xs.erase d) (ns.erase d) (fun _ h => ns.mem_erase_iff.mp h |>.symm)
    (fun i h => ns.mem_erase_iff.mpr (M.maps i (ns.mem_erase_iff.mp h).symm).symm)
  rw [List.length_erase_of_mem dm] at k
  have pos := List.length_pos_of_mem dm
  exact ⟨xs,ns,by omega,inside⟩

theorem from_parts (e : Lines J root mate)
    (inside : ∀ i ∈ J, i ≠ root → (c (mate i) ↔ c i))
    (hr : c root) : Trace J root mate c := by
  refine ⟨root,e.point,hr,.inl rfl,?_⟩
  intro i hi ci bad
  apply Classical.byContradiction
  intro ne
  exact bad.elim ne (fun h => h ((inside _ hi ne).mpr ci))

/-- A proper positive normal cut has one unpaired tip. -/
theorem from_tip (hr : ¬c root)
    (d : V) (hd : d ∈ J) (cd : c d) (out : ¬c (mate d))
    (inside : ∀ i ∈ J, c i → i ≠ d → c (mate i)) : Trace J root mate c := by
  refine ⟨d,hd,cd,.inr out,?_⟩
  intro i hi ci bad
  apply Classical.byContradiction
  intro ne
  exact bad.elim (fun eq => hr (eq ▸ ci)) (fun h => h (inside _ hi ci ne))

/-- One matching edge crosses every positive cut hit in an odd number
of vertices, giving the crossing assertion for such a cut. -/
theorem crosses (M : Match G (fun i => i ∈ J) mate) (hc : G.pos c)
    {xs : List V} (nd : xs.Nodup) (o : xs.length % 2 = 1)
    (inside : ∀ i, i ∈ xs ↔ i ∈ J ∧ c i) :
    ∃ i, i ∈ J ∧ c i ∧ ¬c (mate i) ∧ ∀ j ∈ J, c j → ¬c (mate j) → j = i := by
  classical
  have existsOut : ∃ i ∈ J, c i ∧ ¬c (mate i) := by
    apply Classical.byContradiction
    intro hn
    have k := even M nd (fun i hi => ((inside i).mp hi).1) (by
      intro i hi
      obtain ⟨hj,ci⟩ := (inside i).mp hi
      apply (inside (mate i)).mpr
      exact ⟨M.maps _ hj,Classical.byContradiction (fun n => hn ⟨i,hj,ci,n⟩)⟩)
    omega
  obtain ⟨i,hi,ci,exit⟩ := existsOut
  exact ⟨i,hi,ci,exit,fun j hj cj under => M.tight c hc j i ⟨hj,cj,under⟩ ⟨hi,ci,exit⟩⟩

/-- Case 1 of Lemma 8.5. Match the two central arms by the same
construction as for AP3, then isolate the last receiving piece by
its oddness and its positive-cut constraint. Its final endpoint may
be a retired real vertex. -/
theorem reversed (scene : Scene G f) (nest : Nest G) (x y z : V)
    (a : Arm G f W (K ++ B) (f.rank x) (End G f W (K ++ B)) J v L x)
    (b : Arm G f W (J ++ L) (f.rank x) (End G f W (J ++ L)) K u B y)
    (sweep : Sweep G f (J ++ L) (K ++ B) (f.rank x))
    (chosen : Chosen G f (K ++ B) x y)
    (nd : ((J ++ L) ++ (K ++ B).reverse ++ R).Nodup)
    (mem : z ∈ R) (cut : OneCut G ((J ++ L) ++ (K ++ B).reverse ++ R) R)
    (o : R.length % 2 = 1) (child : Unique G (holes R z)) :
    Unique G (holes ((J ++ L) ++ (K ++ B).reverse ++ R) z) := by
  classical
  obtain ⟨nd',ndR,dis⟩ := List.nodup_append.mp nd
  have nc : ((J ++ L) ++ (K ++ B)).Nodup := by
    obtain ⟨l,r,d⟩ := List.nodup_append.mp nd'
    exact List.nodup_append.mpr ⟨l,(List.reverse_perm _).nodup_iff.mp r,
      fun i hi j hj => d i hi j (List.mem_reverse.mpr hj)⟩
  apply br4 nest (List.subset_append_right _ _) mem cut ndR o child
  apply retype _ (joined scene x y a b nc sweep chosen)
  intro i
  have nr : i ∈ (J ++ L) ++ (K ++ B).reverse → i ∉ R := fun h r => dis i h i r rfl
  simp only [List.mem_append,List.mem_reverse] at nr ⊢
  grind

#print axioms odd
#print axioms from_parts
#print axioms from_tip
#print axioms crosses
#print axioms reversed
end ParityBRLine
