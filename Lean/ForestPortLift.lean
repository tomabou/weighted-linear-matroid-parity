import ForestPortCount
import ParityNonzero
import ParitySenderPair
import ParityProgressWitness
import ParityShieldPrice

/-!
Old odd-route contraction, with the equality of exit heights deduced
from two actual residual matches.  The "closed" terminal case allows v
to be outside the boundary dictionary.  No BR5 against multi-deletions
is imposed.  Recursive lifting builds the full match from local BR4
and a prescribed compressed match, not from a full-match oracle.
-/
namespace ForestPortLift
open Lean.Grind ParityBR ParityBRUnique ParitySenderPair
  ParityProgressShape ParityProgressWitness ParityTight ParityBud
variable {V : Type} {G : Graph V} {W L J U : List V}
  {v y : V} {m : V → V}

section Prices
variable {K P : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] {E : V → V → Prop}
    (d : Dual G E K P)

def traceOdd (J : List V) :=
  ∀ k ∈ d.cs, ∀ i ∈ J, d.S k i = true →
    pop (d.S k) J % 2 = 1 ∨ d.q k = 0

omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] in
theorem noExtra (odd : traceOdd d J) (mem : y ∈ J)
    (ks : List K) (inc : ks ⊆ d.cs) :
    extra d.S d.q y J ks = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [extra,ih (fun _ h => inc (List.mem_cons_of_mem k h))]
    split
    · rename_i h
      rcases odd k (inc List.mem_cons_self) y mem h.1 with e|e
      · omega
      · rw [e]; grind
    · grind

theorem priceOfHole (odd : traceOdd d J) (nd : J.Nodup) (mem : y ∈ J)
    (M : Match G (holes J y) m) :
    height d.S d.cs d.h d.q y = gap d.S d.cs d.h d.q J := by
  classical
  have dom : holes J y = (fun i => i ∈ J.erase y) := by
    funext i
    exact propext (nd.mem_erase_iff.trans and_comm).symm
  rw [dom] at M
  have eq := ParityShieldPrice.graph d (nd.erase y) M
  have a := ParityProgressWitness.remove d.S d.cs d.h d.q
    (List.perm_cons_erase mem).symm
  have z : gap d.S d.cs d.h d.q (J.erase y) = 0 := by
    unfold gap
    rw [eq]
    grind
  rw [z,noExtra d odd mem _ (fun _ h => h)] at a
  grind

def selected (G : Graph V) (L J : List V) (v : V) : Prop :=
  v ∈ L → ∀ y ∈ J, ∀ z ∈ L, z ∉ J → G.edge y z →
    ∀ m, Match G (holes J y) m → y = v

/-- An old terminal inside the cut need not be a candidate when v is
not in L.  For an active exit, all other true boundary vertices have
a height different from v. This includes the old tip. -/
theorem selectByPrice (old : Port G W J v) (mem : v ∈ J)
    (odd : traceOdd d J)
    (distinct : v ∈ L → ∀ y ∈ J, ∀ z ∈ L, z ∉ J → G.edge y z →
      height d.S d.cs d.h d.q y = height d.S d.cs d.h d.q v → y = v) :
    selected G L J v := by
  intro vl i hi z hz out e f F
  obtain ⟨_,M,_⟩ := old.child.unique
  exact distinct vl i hi z hz out e
    ((priceOfHole d odd old.nd hi F).trans (priceOfHole d odd old.nd mem M).symm)
end Prices

structure Piece (G : Graph V) (W L J : List V) (v : V) : Prop where
  old : Port G W J v
  inside : J ⊆ W
  point : v ∈ J
  support : L ⊆ W
  wall : OneCut G W J
  on : ∀ x, holes J v x → x ∈ L
  port : selected G L J v

def residual (L J : List V) (v : V) (U : List V) :=
  ∀ i, i ∈ U ↔ i ∈ L ∧ ¬holes J v i

theorem shrinkWall (c : OneCut G W J) (inc : U ⊆ W) : OneCut G U J := by
  rcases c with one|⟨cut,pos,whereIs⟩
  · exact .inl one
  · exact .inr ⟨cut,pos,fun i hi => whereIs i (inc hi)⟩

theorem interior (b : Piece G W L J v)
    (M : Match G (fun i => i ∈ L) m) :
    Match G (holes J v) m := by
  classical
  let Z : V → Prop := fun x => x = v ∧ v ∉ L
  have dom : (fun i => i ∈ L) = stays (J++L) Z := by
    funext i
    apply propext
    refine ⟨fun hi => ⟨List.mem_append.mpr (.inr hi),fun h => h.2 (h.1 ▸ hi)⟩,?_⟩
    rintro ⟨hi,no⟩
    rcases List.mem_append.mp hi with h|h
    · by_cases e : i = v
      · exact e.symm ▸ Classical.byContradiction (fun nn => no ⟨e,nn⟩)
      · exact b.on i ⟨h,e⟩
    · exact h
  have inc : J ⊆ J++L := fun _ h => List.mem_append.mpr (.inl h)
  have wall := shrinkWall b.wall (U:=J++L) (fun _ h =>
    (List.mem_append.mp h).elim (fun a => b.inside a) (fun a => b.support a))
  have allow : Allowed G Z := fun _ _ _ _ a c => a.2.1.trans c.2.1.symm
  have M' := M
  rw [dom] at M'
  by_cases hv : v ∈ L
  · have on : ∀ i ∈ J, i ∈ L := by
      intro i hi
      by_cases e : i = v
      · exact e.symm ▸ hv
      · exact b.on i ⟨hi,e⟩
    have leave : ∃ y ∈ J, m y ∉ J := by
      apply Classical.byContradiction
      intro no
      have close : ∀ i ∈ J, m i ∈ J :=
        fun i hi => Classical.byContradiction (fun e => no ⟨i,hi,e⟩)
      have a := even M b.old.nd on close
      have c := b.old.odd
      omega
    obtain ⟨i,hi,out⟩ := leave
    have sub := strip M' inc wall allow b.old.nd b.old.odd
      (.inl (show leaves J Z m i from ⟨hi,fun e => e.2 hv,out⟩))
    have eq := b.port hv i hi _ (M.maps i (on i hi)) out (M.edge i (on i hi)) m sub
    rw [eq] at sub
    exact sub
  · exact strip M' inc wall allow b.old.nd b.old.odd (.inr ⟨b.point,rfl,hv⟩)

theorem split (b : Piece G W L J v) (r : residual L J v U)
    (M : Match G (fun i => i ∈ L) m) :
    Match G (holes J v) m ∧ Match G (fun i => i ∈ U) m := by
  have f := interior b M
  refine ⟨f, complement M f (fun i hi hu => ((r i).mp hu).2 hi) ?_⟩
  intro i
  rw [r]
  change i ∈ L ↔ holes J v i ∨ _
  have a := b.on i
  grind

/-- One lifting step, using only the old BR4 and the smaller matching.
The unique matching on the assembled domain is constructed here. -/
theorem liftOne (b : Piece G W L J v) (r : residual L J v U)
    (small : Unique G (fun i => i ∈ U)) :
    Unique G (fun i => i ∈ L) := by
  classical
  obtain ⟨f,F,uf⟩ := b.old.child.unique
  obtain ⟨g,A,ug⟩ := small
  let n := fun x => if holes J v x then f x else g x
  have left : ∀ x, holes J v x → n x = f x := fun _ h => ite_eq_left h
  have right : ∀ x ∈ U, n x = g x := fun i h => ite_eq_right ((r i).mp h).2
  have parts : ∀ x ∈ L, holes J v x ∨ x ∈ U := by
    intro x hx
    by_cases h : holes J v x
    · exact .inl h
    · exact .inr ((r x).mpr ⟨hx,h⟩)
  have hit : ∀ x ∈ L, n x ∈ L ∧ n (n x) = x ∧ x ≠ n x ∧ G.edge x (n x) := by
    intro x hx
    rcases parts x hx with h|h
    · have h' := F.maps _ h
      rw [left _ h, left _ h']
      exact ⟨b.on _ h',F.inv _ h,F.non _ h,F.edge _ h⟩
    · have h' := A.maps _ h
      rw [right _ h,right _ h']
      exact ⟨((r _).mp h').1,A.inv _ h,A.non _ h,A.edge _ h⟩
  refine ⟨n, ⟨fun i a => (hit i a).1,fun i a => (hit i a).2.1,
    fun i a => (hit i a).2.2.1,fun i a => (hit i a).2.2.2,?_⟩,?_⟩
  · intro c hc i j hi hj
    have localCase : ∀ x, x ∈ L ∧ c x ∧ ¬c (n x) →
        Few (fun y => y ∈ L ∧ c y ∧ ¬c (n y)) ∨ (x ∈ U ∧ c x ∧ ¬c (g x)) := by
      intro x hx
      rcases parts x hx.1 with p|p
      · exact .inl (crossings (block b.old b.inside b.point) F
          (fun _ h => b.support h) left hc p.1 hx.2.1)
      · exact .inr ⟨p,hx.2.1,by rw [← right _ p]; exact hx.2.2⟩
    rcases localCase i hi with f0|i0
    · exact f0 i j hi hj
    rcases localCase j hj with f0|j0
    · exact f0 i j hi hj
    exact A.tight _ hc i j i0 j0
  · intro k M i hi
    obtain ⟨l,r'⟩ := split b r M
    rcases parts i hi with p|p
    · exact (uf k l i p).trans (left _ p).symm
    · exact (ug k r' i p).trans (right _ p).symm

/-- A finite sequence of old odd cuts to contract. Each step removes
exactly J minus the designated endpoint. The endpoint survives precisely
when present before the step. -/
inductive Peel (G : Graph V) (W : List V) : List V → List V → Prop
  | done (L : List V) : Peel G W L L
  | step {L J U T : List V} {v : V} (b : Piece G W L J v) (r : residual L J v U)
      (tail : Peel G W U T) : Peel G W L T

theorem lift (s : Peel G W L U) (ports : Unique G (fun i => i ∈ U)) :
    Unique G (fun i => i ∈ L) := by
  induction s with
  | done => exact ports
  | step b r _ ih => exact liftOne b r (ih ports)

open ForestPortCount
variable {P Q : List V} {w : List (V × V)}

theorem wires (nd : (ends w).Nodup)
    (edges : ∀ e ∈ w, G.edge e.1 e.2 ∧ G.edge e.2 e.1) :
    ∃ f : V → V, ∀ i ∈ ends w,
      f i ∈ ends w ∧ f (f i) = i ∧ i ≠ f i ∧ G.edge i (f i) := by
  classical
  induction w with
  | nil => exact ⟨id,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons e w ih =>
    rcases e with ⟨a,b⟩
    change (a::b::ends w).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,_root_.not_or] at nd
    obtain ⟨⟨ab,na⟩,nb,rest⟩ := nd
    obtain ⟨f,hf⟩ := ih rest (fun _ h => edges _ (List.mem_cons_of_mem _ h))
    let g : V → V := fun i => if i = a then b else if i = b then a else f i
    have p : g a = b := ite_eq_left rfl
    have q : g b = a := by simp [g,Ne.symm ab]
    have old : ∀ i ∈ ends w, g i = f i := by
      intro i hi
      have x : i ≠ a := fun eq => na (eq ▸ hi)
      have y : i ≠ b := fun eq => nb (eq ▸ hi)
      simp [g,x,y]
    refine ⟨g,?_⟩
    have hit := edges (a,b) List.mem_cons_self
    intro i hi
    change i ∈ a::b::ends w at hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|hi
    · rw [p,q]
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,rfl,ab,hit.1⟩
    · rw [q,p]
      exact ⟨List.mem_cons_self,rfl,Ne.symm ab,hit.2⟩
    · obtain ⟨mem,inv,non,edge⟩ := hf i hi
      rw [old _ hi,old _ mem]
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem),inv,non,edge⟩

/-- A prescribed list of two-way tight edges on the ports gives an
actual compressed match. In the contracted graph no old positive cut
contains two of the exposed points. -/
theorem wiring (nd : (P++Q).Nodup) (cover : (ends w).Perm (P++Q))
    (edges : ∀ e ∈ w, G.edge e.1 e.2 ∧ G.edge e.2 e.1)
    (narrow : ∀ c, G.pos c → Few (fun i => i ∈ P++Q ∧ c i)) :
    ∃ m, Match G (live P Q) m := by
  obtain ⟨f,hf⟩ := wires (cover.symm.nodup nd) edges
  have mem : ∀ i, i ∈ ends w ↔ live P Q i :=
    fun _ => cover.mem_iff.trans List.mem_append
  have hit : ∀ i, live P Q i →
      live P Q (f i) ∧ f (f i) = i ∧ i ≠ f i ∧ G.edge i (f i) := by
    intro i hi
    obtain ⟨h,a⟩ := hf i ((mem i).mpr hi)
    exact ⟨(mem _).mp h,a⟩
  refine ⟨f,fun i h => (hit i h).1,fun i h => (hit i h).2.1,
    fun i h => (hit i h).2.2.1,fun i h => (hit i h).2.2.2,?_⟩
  exact fun c hc i j hi hj => narrow c hc i j
    ⟨List.mem_append.mpr hi.1,hi.2.1⟩ ⟨List.mem_append.mpr hj.1,hj.2.1⟩

theorem assemble (s : Peel G W L (P++Q)) (nd : (P++Q).Nodup)
    (cover : (ends w).Perm (P++Q))
    (edges : ∀ e ∈ w, G.edge e.1 e.2 ∧ G.edge e.2 e.1)
    (narrow : ∀ c, G.pos c → Few (fun i => i ∈ P++Q ∧ c i))
    (b : shape G P Q) (one : inlet G P Q) :
    Unique G (fun i => i ∈ L) := by
  obtain ⟨_,M⟩ := wiring nd cover edges narrow
  obtain ⟨p,q,_⟩ := List.nodup_append.mp nd
  exact lift s (retype (fun _ => List.mem_append.symm) (ForestPortCount.unique p q b one M))

section Digits
open ParityCode ParityPrice
variable {B K D R : Type} [IntModule R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedAdd R] {sc : Scalars R}
  {price : B → Lex R} {forest : ForestSidon.Model B K D}
  (h : ForestDigits.Data sc forest.digit price) {f : V → B} {t : V → Lex R}
  {zero : Lex R}
  (g : Incidence G P Q forest price f t zero)

include h g in
theorem byDigits (s : Peel G W L (P++Q)) (nd : (P++Q).Nodup)
    (cover : (ends w).Perm (P++Q))
    (edges : ∀ e ∈ w, G.edge e.1 e.2 ∧ G.edge e.2 e.1)
    (narrow : ∀ c, G.pos c → Few (fun i => i ∈ P++Q ∧ c i))
    (cases : (P.length = Q.length ∧ ∃ a b, forest.unit a ≠ forest.unit b ∧
          price a + price b = zero ∧ ∀ x ∈ P, f x ≠ a) ∨
        P.length = Q.length + 2) :
    Unique G (fun i => i ∈ L) := by
  apply assemble s nd cover edges narrow _ (fromInlets h g)
  rcases cases with ⟨len,a,b,units,e,out⟩|len
  · exact .inl ⟨len,missing h g units e out⟩
  · exact .inr ⟨len,fromSidon h g⟩
end Digits

theorem minorIsNonzero {K T F : Type} [IntModule T] [LE T] [LT T]
    [Std.IsLinearOrder T] [Std.LawfulOrderLT T] [OrderedAdd T]
    [Field F] {A : V → V → F} {R C : List V}
    (d : Dual G (ParityNonzero.edge A R C) K T)
    (full : (R++C).Nodup) (s : Peel G W (R++C) (P++Q)) (nd : (P++Q).Nodup)
    (cover : (ends w).Perm (P++Q))
    (edges : ∀ e ∈ w, G.edge e.1 e.2 ∧ G.edge e.2 e.1)
    (narrow : ∀ c, G.pos c → Few (fun i => i ∈ P++Q ∧ c i))
    (b : shape G P Q) (one : inlet G P Q) :
    R.length = C.length ∧ ParityOptimal.minor A R C ≠ 0 ∧ ParityRank.Free A R C := by
  classical
  exact ParityNonzero.nonsingular full (ParityTight.unique d full
    (assemble s nd cover edges narrow b one))

#print axioms noExtra
#print axioms priceOfHole
#print axioms selectByPrice
#print axioms shrinkWall
#print axioms interior
#print axioms split
#print axioms liftOne
#print axioms lift
#print axioms wires
#print axioms wiring
#print axioms assemble
#print axioms byDigits
#print axioms minorIsNonzero
end ForestPortLift
