import BoardDoorMate
/-!
# Reading the old constituent headings

A block identifier is emitted exactly at the occurrence of its stem.
The slot is an ordinary singleton or a nonempty trace of a stored
positive mask. Its odd parity and single crossing are consequences.
-/
namespace BoardWalk
open ParityBR ForestLine.Executable

def cell (L : List Nat) (t : Nat) (key : Nat → Nat) (l : Nat) :=
  ∃ i∈L, i≠t ∧ key i=l

def piece (key : Nat → Nat) (pool : Nat → Roster) (t l i : Nat) :=
  i≠t ∧ key i=l ∧ i≠(pool l).stem

instance (key : Nat → Nat) (pool : Nat → Roster) (t l i : Nat) :
    Decidable (piece key pool t l i) := by unfold piece;infer_instance

def boxes (L : List Nat) (t : Nat) (key : Nat → Nat) (pool : Nat → Roster) :=
  (L.filter (fun i => decide (i≠t ∧ i=(pool (key i)).stem))).map key

def slice (L : List Nat) (t : Nat) (key : Nat → Nat) (pool : Nat → Roster) (l : Nat) :=
  L.filter (fun i => decide (piece key pool t l i))

def bookTiles (L : List Nat) (t g : Nat) (key : Nat → Nat) (pool : Nat → Roster)
    (mate : Nat → Nat) : Tiles :=
  ⟨L,boxes L t key pool,key,fun l => (pool l).stem,slice L t key pool,mate,g,t⟩

structure Parts (L : List Nat) (t : Nat) (key : Nat → Nat) (pool : Nat → Roster)
    (G : Graph Nat) : Prop where
  root : ∀ l, cell L t key l → (pool l).stem ∈ L ∧ (pool l).stem≠t ∧ key (pool l).stem=l
  occupied : ∀ l, cell L t key l → ∃ i∈L, piece key pool t l i
  mark : ∀ l, cell L t key l →
    (∀ i∈L, piece key pool t l i → ∀ j∈L, piece key pool t l j → i=j) ∨
    ∃ S : Nat → Bool, G.pos (fun i=>S i=true) ∧ ∀ i∈L, S i=true ↔ piece key pool t l i

variable {L : List Nat} {t g l i j : Nat} {key mate : Nat → Nat}
  {pool : Nat → Roster} {G : Graph Nat}

theorem sliced : i∈slice L t key pool l ↔ i∈L ∧ piece key pool t l i := by
  simp only [slice,List.mem_filter,decide_eq_true_eq]

namespace Parts
variable (z : Parts L t key pool G)
include z

theorem boxed : l∈boxes L t key pool ↔ cell L t key l := by
  constructor
  · intro m
    obtain ⟨i,mi,k⟩ := List.mem_map.mp m
    obtain ⟨p,q⟩ := List.mem_filter.mp mi
    exact ⟨i,p,(of_decide_eq_true q).1,k⟩
  intro keep
  obtain ⟨a,b,c⟩ := z.root _ keep
  exact List.mem_map.mpr ⟨(pool l).stem,List.mem_filter.mpr
    ⟨a,decide_eq_true ⟨b,by rw [c]⟩⟩,c⟩

omit z in
theorem once (nd : L.Nodup) : (boxes L t key pool).Nodup := by
  unfold boxes
  induction L with
  | nil => simp
  | cons x tail ih =>
    have out := (List.nodup_cons.mp nd).1
    have rest := ih (List.nodup_cons.mp nd).2
    rw [List.filter_cons]
    split
    next yes =>
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_,rest⟩
      intro mem
      obtain ⟨y,my,e⟩ := List.mem_map.mp mem
      have a := (of_decide_eq_true yes).2
      have b := (of_decide_eq_true (List.mem_filter.mp my).2).2
      have same : y=x := b.trans ((congrArg (fun l => (pool l).stem) e).trans a.symm)
      exact out (same ▸ (List.mem_filter.mp my).1)
    exact rest

theorem one (keep : cell L t key l) : OneCut G L (slice L t key pool l) := by
  rcases z.mark _ keep with alone|⟨S,pos,test⟩
  · left
    intro x y mx my
    obtain ⟨a,b⟩ := sliced.mp mx
    obtain ⟨c,d⟩ := sliced.mp my
    exact alone x a b y c d
  right
  exact ⟨_,pos,fun i mi => by rw [test _ mi,sliced];exact ⟨fun h=>⟨mi,h⟩,fun h=>h.2⟩⟩

theorem odd (nd : L.Nodup)
    (word : ∀ S, G.pos (fun i=>S i=true) → ParitySenderCuts.Odd S L)
    (keep : cell L t key l) : (slice L t key pool l).length%2=1 := by
  obtain ⟨x,mx,v⟩ := z.occupied _ keep
  have mem : x∈slice L t key pool l := sliced.mpr ⟨mx,v⟩
  rcases z.mark _ keep with alone|⟨S,pos,test⟩
  · have p : (slice L t key pool l).Perm [x] := by
      apply ParityInvariantTriangle.equal (nd.filter _) (by simp)
      intro i
      rw [List.mem_singleton]
      exact ⟨fun m=>alone i (sliced.mp m).1 (sliced.mp m).2 x mx v,fun h=>h.symm ▸ mem⟩
    rw [p.length_eq];rfl
  have q : (slice L t key pool l).Perm (L.filter S) := by
    apply ParityInvariantTriangle.equal (nd.filter _) (nd.filter _)
    intro i
    rw [List.mem_filter,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun e=>⟨e.1,(test _ e.1).mpr e.2⟩,fun e=>⟨e.1,(test _ e.1).mp e.2⟩⟩
  rw [q.length_eq,←ParityConnectGate.popLength]
  exact word _ pos (fun no => (ParityTight.zero _).mp no x mx ((test x mx).mpr v))


theorem layout (nd : L.Nodup) (entry : g∈L) (terminal : t∈L) (apart : g≠t)
    (word : ∀ S, G.pos (fun i=>S i=true) → ParitySenderCuts.Odd S L)
    (matching : Match G (stays L (· = g)) mate) :
    (bookTiles L t g key pool mate).Layout G := by
  refine ⟨nd,entry,terminal,apart,?_,?_,?_,?_,?_,?_,?_,matching⟩
  · exact fun i m n => z.boxed.mpr ⟨i,m,n,rfl⟩
  · exact fun l m => z.root l (z.boxed.mp m)
  · exact fun _ _ _ m => (sliced.mp m).1
  · exact fun _ _ i mi => ⟨fun m=>(sliced.mp m).2,fun p=>sliced.mpr ⟨mi,p⟩⟩
  · exact fun _ _ => nd.filter _
  · exact fun _ m => z.odd nd word (z.boxed.mp m)
  exact fun _ m => z.one (z.boxed.mp m)

#print axioms odd
#print axioms once
#print axioms layout
end Parts
end BoardWalk
