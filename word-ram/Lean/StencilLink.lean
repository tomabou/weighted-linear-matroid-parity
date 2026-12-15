import StencilCode
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A fully charged, unary-integer installer for aligned skip links.
All rows are streamed contiguously. The offset is computed only once.
Other high index words and all field words remain unchanged. -/
namespace StencilLink
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)
variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {p w k i j b m n r c d : Nat}

def lowSafe (k : Nat) := k<10 ∨ 14≤k
def stable (p n k : Nat) := lowSafe k ∧ (k<p ∨ p+n≤k)

structure Prefix (p w n : Nat) (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ k, stable p n k → y.ix k=x.ix k
  dest : y.ix 10=p+n
  src : y.ix 11=p+n+w
  words : ∀ k, k<n → y.ix (p+k)=p+k+w

structure Outer (p w n i : Nat) (x y : Tape F) : Prop extends Prefix p w (i*n) x y where
  count : y.ix 12=i

structure Inner (p w n i j : Nat) (x y : Tape F) : Prop extends Prefix p w (i*n+j) x y where
  rowNo : y.ix 12=i
  colNo : y.ix 13=j

def cell : List Atom := [.save 10 11,.inc 10,.inc 11,.inc 13]
def strand (c : Nat) := .atom (.set 13 0) ;;ₜ .loop 13 c (block cell)
def row (c : Nat) := strand c ;;ₜ .atom (.inc 12)
def grid (r c : Nat) := Cmd.loop 12 r (row c)

omit [DecidableEq F] in
theorem next (hi : 22≤p) (s : Inner p w n i j x y) :
    Inner p w n i (j+1) x (after y cell) := by
  have dest := s.dest
  have src := s.src
  refine ⟨⟨s.mem,?_,?_,?_,?_⟩,?_,?_⟩
  · intro k hk
    have h := s.fixed k (by unfold stable lowSafe at *;omega)
    simp only [cell,after,act,setI,put,dest]
    unfold stable lowSafe at hk
    grind
  · simp [cell,after,act,setI,put,dest,show 10≠p+(i*n+j) by omega];omega
  · simp [cell,after,act,setI,put,dest,src,show 11≠p+(i*n+j) by omega];omega
  · intro k hk
    by_cases same : k=i*n+j
    · subst k
      simp only [cell,after,act,setI,put,dest,src];grind
    have h := s.words k (by omega)
    simp only [cell,after,act,setI,put,dest];grind
  · simp only [cell,after,act,setI,put,dest];have := s.rowNo;grind
  simp only [cell,after,act,setI,put,dest];have := s.colNo;grind

theorem sweep (hi : 22≤p) (s : Outer p w n i x y) (csmall : c<10)
    (cols : x.ix c=n) :
    ∃ z, Runs (row c) y z (6*n+3) ∧ Outer p w n (i+1) x z := by
  let t := act y (.set 13 0)
  have first : Inner p w n i 0 x t := by
    refine ⟨⟨s.mem,?_,s.dest,s.src,?_⟩,s.count,rfl⟩
    · intro k hk
      have eq := s.fixed k hk
      have : k≠13 := by unfold stable lowSafe at hk;omega
      simp [t,act,setI,put,this,eq]
    intro k hk
    simpa [t,act,setI,put,show p+k≠13 by omega] using s.words k hk
  have count {q : Nat} {z : Tape F} (h : Inner p w n i q x z) : z.ix c=n :=
    (h.fixed c (by unfold stable lowSafe;omega)).trans cols
  obtain ⟨z,g,last⟩ := iterate (i:=13) (j:=c) (n:=n) (k:=4) (body:=block cell)
    (fun j u => Inner p w n i j x u) first
    (fun _ lt _ h => ⟨by rw [h.colNo,count h];exact lt,_,straight _ _,next hi h⟩)
    (fun _ h => by rw [h.colNo,count h];exact Nat.le_refl _)
  refine ⟨_,(((Runs.atom y (.set 13 0)).seq g).seq (Runs.atom z (.inc 12))).mono
    (by omega),?_⟩
  refine ⟨?_,by simp [act,setI,put,last.rowNo]⟩
  rw [Nat.succ_mul]
  refine ⟨last.mem,?_,last.dest,last.src,?_⟩
  · intro k hk
    have eq := last.fixed k hk
    have : k≠12 := by unfold stable lowSafe at hk;omega
    simp [act,setI,put,this,eq]
  · intro k hk
    simpa [act,setI,put,show p+k≠12 by omega] using last.words k hk

def init (d : Nat) : List Atom := [.mov 10 d,.mov 11 d,.set 12 0,.set 13 0]
def shift : List Atom := [.inc 11,.inc 13]
def begin (d b : Nat) := block (init d) ;;ₜ .loop 13 b (block shift)
def cmd (d b r c : Nat) := begin d b ;;ₜ grid r c
def cost (w m n : Nat) := 4*w+5+(m*(6*n+5)+1)

theorem start (x : Tape F) (safe : lowSafe d) (ptr : x.ix d=p)
    (small : b<10) (step : x.ix b=w) (n : Nat) :
    ∃ z, Runs (begin d b) x z (4*w+5) ∧ Outer p w n 0 x z := by
  let I (i : Nat) (z : Tape F) := z.mem=x.mem ∧ (∀ k, lowSafe k → z.ix k=x.ix k) ∧
    z.ix 10=p ∧ z.ix 11=p+i ∧ z.ix 12=0 ∧ z.ix 13=i
  have first : I 0 (after x (init d)) := by
    unfold I
    refine ⟨rfl,?_,?_,?_,rfl,rfl⟩
    all_goals
      simp only [init,after,act,setI,put,Nat.add_zero]
      intros
      unfold lowSafe at *
      grind
  obtain ⟨z,g,h⟩ := iterate (i:=13) (j:=b) (n:=w) (k:=2) (body:=block shift) I first
    (by
      intro i lt y old
      obtain ⟨mem,fix,ten,eleven,twelve,thirteen⟩ := old
      refine ⟨by rw [thirteen,fix _ (Or.inl small),step];exact lt,_,straight y shift,
        mem,?_,ten,?_,twelve,?_⟩
      · intro k hk
        simp only [shift,after,act,setI,put]
        have eq := fix k hk
        unfold lowSafe at hk
        grind
      · simp [shift,after,act,setI,put,eleven,Nat.add_assoc]
      simp [shift,after,act,setI,put,thirteen])
    (by intro y h;rw [h.2.1 _ (Or.inl small),h.2.2.2.2.2,step];exact Nat.le_refl _)
  obtain ⟨mem,fix,ten,eleven,twelve,_⟩ := h
  refine ⟨z,((straight x (init d)).seq g).mono (by simp [init];omega),?_⟩
  exact ⟨⟨mem,fun k hk => fix k hk.1,by simpa using ten,by simpa using eleven,
    fun _ lt => by simp at lt⟩,twelve⟩

theorem run (hi : 22≤p) (safe : lowSafe d) (ptr : x.ix d=p)
    (small : b<10) (step : x.ix b=w) (rs : r<10) (rows : x.ix r=m)
    (cs : c<10) (cols : x.ix c=n) :
    ∃ y, Runs (cmd d b r c) x y (cost w m n) ∧ Prefix p w (m*n) x y := by
  obtain ⟨z,g,first⟩ := start x safe ptr small step n
  have count {q : Nat} {z : Tape F} (h : Outer p w n q x z) : z.ix r=m :=
    (h.fixed r (by unfold stable lowSafe;omega)).trans rows
  obtain ⟨y,e,h⟩ := iterate (i:=12) (j:=r) (n:=m) (k:=6*n+3) (body:=row c)
    (fun i y => Outer p w n i x y) first
    (fun _ lt _ h => ⟨by rw [h.count,count h];exact lt,sweep hi h cs cols⟩)
    (fun _ h => by rw [h.count,count h];exact Nat.le_refl _)
  exact ⟨y,g.seq e,h.toPrefix⟩

#print axioms sweep
#print axioms start
#print axioms run
end StencilLink
