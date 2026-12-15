import StencilQuiet

/-! Harvest the opposite sparse side for a retirement. The requested
entry is part of one sparse side alone, not the current matrix value:
neither a rank dot product nor the retiring sparse side is included. -/
namespace StencilSlice
open Lean.Grind StencilCode StencilModel StencilDirectory StencilIndexState StencilRankLayout
  StencilQuiet ParityMachine
open RollCode (Tape setI setF)
open FiveStore (Store Sparse Vec)
open TensorBlocks (Table)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s : Store F} {col : Bool} {d i j N w D : Nat} {t : Table}

def single (s : Store F) (i j : Nat) (col : Bool) :=
  if col then FiveStore.act (fun k => s.base k j) i (s.left i)
  else FiveStore.act (s.base i) j (s.right j)

def vector (s : Store F) (d : Nat) (col : Bool) (i : Nat) :=
  if col then single s i d true else single s d i false

omit [DecidableEq F] in
theorem mix (m : Sparse F) (v : Vec F) (i : Nat) :
    wt m i*v (src m i)+v i=FiveStore.act v i (m i) := by
  unfold src wt
  cases e : m i with
  | none => simp [FiveStore.act,Semiring.zero_mul];grind
  | some q => simp [FiveStore.act,Semiring.add_comm]

def finish (col : Bool) : List Atom :=
  [if col then .mul 13 14 else .mul 18 17,.store 22 15,.mov 9 19]
def cell (col : Bool) := StencilRead.prepare ;;ₜ block (finish col)
def cost (w : Nat) := 24+1072*w+3

structure Stored (x y : Tape F) (v : F) : Prop where
  fixed : ∀ k, k<7 ∨ k=9 ∨ 22≤k → y.ix k=x.ix k
  value : y.mem (x.ix 22)=v
  stable : ∀ k, 0<k → k≠x.ix 22 → y.mem k=x.mem k

theorem store (col : Bool) (p : StencilCellRead.Pointers x s i j)
    (_out : 0<x.ix 22) :
    ∃ y, Runs (block (finish col)) x y 3 ∧
      (∀ k, k≠9 → y.ix k=x.ix k) ∧ y.ix 9=x.ix 19 ∧
      y.mem (x.ix 22)=single s i j col ∧
      ∀ k, 0<k → k≠x.ix 22 → y.mem k=x.mem k := by
  have addr := p.all 15 (by decide) (by decide)
  refine ⟨_,straight x _,?_,?_,?_,?_⟩
  · intro k ne
    cases col <;> simp [finish,after,act,setI,setF,put,ne]
  · cases col <;> rfl
  · cases col
    · simp [finish,after,act,setI,setF,put,single,p.weightRight,p.rightSelected,p.base,
        show x.ix 15≠0 by omega]
      exact mix _ _ _
    simp [finish,after,act,setI,setF,put,single,p.weightLeft,p.leftSelected,p.base,
      show x.ix 15≠0 by omega]
    exact mix _ (fun k => s.base k j) _
  intro k pos ne
  cases col <;> simp [finish,after,act,setI,setF,put,ne,show k≠0 by omega]

theorem read (col : Bool) (p : Live t s N w x) (q : Indexed t N w D x)
    (room : N≤64*w*w) (hi : i<N) (hj : j<N)
    (a : x.ix 20=D+i*9) (b : x.ix 21=D+j*9) (out : 0<x.ix 22) :
    ∃ y, Runs (cell col) x y (cost w) ∧ Stored x y (single s i j col) := by
  obtain ⟨z,e,r⟩ := StencilRead.setup q.built p.positive room hi hj (p.left i hi) (p.right j hj)
    a b (p.rows i hi) (p.cols j hj)
  have lift := r.fixed 22 (by omega)
  obtain ⟨y,g,f,c,v,h⟩ := store col (StencilRead.pointers q.built p hi hj r) (by omega)
  rw [lift] at v h
  refine ⟨y,e.seq g,?_,v,fun k l n => (h k l n).trans (congrFun r.mem k)⟩
  intro k ok
  by_cases t : k=9
  · subst k
    exact c.trans r.count
  exact (f _ t).trans (r.fixed _ (by omega))

def route (col : Bool) : List Atom :=
  if col then [.mov 20 25,.mov 21 24] else [.mov 20 24,.mov 21 25]

def load (col : Bool) := block (route col) ;;ₜ cell col

theorem harvest (col : Bool) (p : Live t s N w x) (q : Indexed t N w D x)
    (room : N≤64*w*w) (hd : d<N) (hi : i<N)
    (a : x.ix 24=D+d*9) (b : x.ix 25=D+i*9) (out : 0<x.ix 22) :
    ∃ y, Runs (load col) x y (2+cost w) ∧ Stored x y (vector s d col i) := by
  let z := after x (route col)
  have e : Runs (block (route col)) x z 2 := by cases col <;> exact straight x _
  have f (k : Nat) (h : k<7 ∨ k=9 ∨ 22≤k) : z.ix k=x.ix k := by
    cases col <;> simp [z,route,after,act,setI,put,show k≠20 by omega,show k≠21 by omega]
  have m : z.mem=x.mem := by cases col <;> rfl
  have r : Hold x z := ⟨fun _ h => f _ (by unfold Fixed at h;omega),by rw [m];intros;rfl⟩
  have dest := f 22 (by omega)
  suffices ∃ y, Runs (cell col) z y (cost w) ∧ Stored z y (vector s d col i) by
    obtain ⟨y,g,k⟩ := this
    refine ⟨y,e.seq g,fun _ h => (k.fixed _ h).trans (f _ h),by rw [←dest];exact k.value,?_⟩
    intro j l n
    exact (k.stable j l (by omega)).trans (congrFun m j)
  cases col
  · exact read false (r.live p) (r.indexed p q) room hd hi a b (by omega)
  exact read true (r.live p) (r.indexed p q) room hi hd b a (by omega)

#print axioms mix
#print axioms store
#print axioms read
#print axioms harvest
end StencilSlice
