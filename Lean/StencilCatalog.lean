import StencilCursor
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A single loop constructs the nine-word directory, the raw-label map
and the reverse cache links. The code and all descriptor placements
are independent of both the queried labels and the field.
-/
namespace StencilCatalog
open Lean.Grind StencilCode StencilCursor StencilDirectory StencilPort ParityMachine
open RollCode (Tape setI)
open TensorBlocks (Table)
variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {t : Table}
  {p : Layout} {N w D i T : Nat}

structure Shape (p : Layout) (T : Nat) : Prop where
  pos : 0<p.w
  low : 22≤T
  first : T+p.N≤p.D
  second : p.D+p.N*9≤p.C

def outside (p : Layout) (T i k : Nat) := clean k ∧
  (k<T ∨ T+i≤k) ∧ (k<p.D ∨ p.D+i*9≤k) ∧ (k<p.C ∨ p.C+i≤k)

structure Installed (p : Layout) (T i : Nat) (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  stable : ∀ k, outside p T i k → y.ix k=x.ix k
  label : ∀ j, j<i → y.ix (T+j)=desc p j
  node : ∀ j, j<i → Node p y j

def init (H : Nat) : List Atom :=
  [.set 8 (H+8),.mov 10 (H+5),.mov 11 0,.mov 12 (H+2),.mov 13 (H+1),
    .mov 14 (H+4),.mov 15 (H+3),.mov 16 3,.mov 17 (H+5),.set 18 0,
    .set 19 0,.mov 20 (H+6),.set 21 0]
def setup (t : Table) := block (init (header t)) ;;ₜ StencilBump.cmd 10 1
def cmd (t : Table) := setup t ;;ₜ .loop 21 1 StencilCursor.cmd
def cost (p : Layout) := 13+StencilBump.fee p.N+(p.N*(StencilCursor.cost p+2)+1)

omit [Field F] [DecidableEq F] in
theorem more (h : Shape p T) (lt : i<p.N)
    (s : Installed p T i x y) (r : Emitted p T i y z) :
    Installed p T (i+1) x z := by
  obtain ⟨_,a,b,c⟩ := h
  refine ⟨r.mem.trans s.mem,?_,?_,?_⟩
  · intro k hk
    unfold outside at hk
    exact (r.stable _ hk.1 (by omega) (by omega) (by unfold desc;omega)).trans
      (s.stable _ ⟨hk.1,by omega⟩)
  · intro j hj
    by_cases hit : j=i
    · subst j;exact r.label
    exact (r.stable _ (by unfold clean;omega) (by omega) (by omega)
      (by unfold desc;omega)).trans (s.label j (by omega))
  intro j hj
  by_cases hit : j=i
  · subst j;exact r.node
  have d := s.node j (by omega)
  have eq (k : Nat) (hk : desc p j≤k ∧ k<desc p j+9 ∨ k=p.C+j) : z.ix k=y.ix k := by
    unfold desc at hk
    exact r.stable _ (by unfold clean;omega) (by omega) (by omega) (by unfold desc;omega)
  exact ⟨(eq _ (by omega)).trans d.u,(eq _ (by omega)).trans d.lc,
    (eq _ (by omega)).trans d.base,(eq _ (by omega)).trans d.lp,
    (eq _ (by omega)).trans d.rc,(eq _ (by omega)).trans d.v,
    (eq _ (by omega)).trans d.rp,(eq _ (by omega)).trans d.quotient,
    (eq _ (by omega)).trans d.remainder,(eq _ (by omega)).trans d.cache⟩

theorem sweep (h : Shape p T) (s : Installed p T 0 x y) (init : Cursor p T 0 y) :
    ∃ z, Runs (.loop 21 1 StencilCursor.cmd) y z (p.N*(StencilCursor.cost p+2)+1) ∧
      Installed p T p.N x z := by
  obtain ⟨z,g,r,_⟩ := iterate (i:=21) (j:=1) (n:=p.N) (body:=StencilCursor.cmd)
    (k:=StencilCursor.cost p) (fun i y => Installed p T i x y ∧ Cursor p T i y) ⟨s,init⟩
    (by
      intro i lt u old
      obtain ⟨prefixRun,state⟩ := old
      have := h.first
      have := h.second
      obtain ⟨v,e,t⟩ := StencilCursor.run h.pos h.low (by unfold desc;omega)
        (by unfold desc;omega) state
      exact ⟨by rw [state.index,state.dim];exact lt,v,e,more h lt prefixRun t,t.cursor⟩)
    (fun _ g => by rw [g.2.index,g.2.dim];exact Nat.le_refl _)
  exact ⟨z,g,r⟩

theorem start (t : Table) (x : Tape F) (dim : x.ix 1=N) (width : x.ix 5=w)
    (dir : D=x.ix (header t+5)+N) :
    let p := layout t N w D x
    ∃ y, Runs (setup t) x y (13+StencilBump.fee N) ∧
      Installed p (header t+8) 0 x y ∧ Cursor p (header t+8) 0 y := by
  let H := header t
  have lo : 22≤H := (headroom t).1
  let z := after x (init H)
  have fixed (k : Nat) (hk : clean k) : z.ix k=x.ix k := by
    unfold clean at hk
    have ne : k≠8 ∧ k≠10 ∧ k≠11 ∧ k≠12 ∧ k≠13 ∧ k≠14 ∧ k≠15 ∧ k≠16 ∧ k≠17 ∧ k≠18 ∧ k≠19 ∧ k≠20 ∧ k≠21 := by omega
    simp only [z,init,after,act,setI,put,ne,if_false]
  obtain ⟨y,e,r⟩ := StencilBump.run (by decide : 10≠7) (by decide : 1≠7) (by decide)
    ((fixed 1 (by unfold clean;omega)).trans dim)
  have fresh : Installed (layout t N w D x) (H+8) 0 x y := by
    refine ⟨r.mem,?_,fun _ lt => by omega,fun _ lt => by omega⟩
    intro k h
    have ok := h.1
    unfold clean at ok
    exact (r.fixed _ (by omega) (by omega)).trans (fixed k h.1)
  refine ⟨y,(straight x (init H)).seq e,fresh,?_⟩
  have high : H≠1 ∧ H≠2 ∧ H≠3 ∧ H≠4 ∧ H≠5 ∧ H≠6 ∧ H≠7 ∧ H≠8 ∧ H≠9 ∧ H≠10 ∧ H≠11 ∧ H≠12 ∧ H≠13 ∧ H≠14 ∧ H≠15 ∧ H≠16 ∧ H≠17 ∧ H≠18 ∧ H≠19 ∧ H≠20 ∧ H≠21 := by omega
  have eD : D=x.ix (H+5)+N := dir
  change Cursor (layout t N w D x) (H+8) 0 y
  constructor
  all_goals
    first
    | rw [r.fixed _ (by decide) (by decide)]
    | rw [r.value]
  all_goals
    change _=_
    simp only [z,init,after,act,setI,put,if_true,if_false,Nat.reduceEqDiff,
      high,urow,row,layout,desc,Nat.zero_mul,Nat.add_zero,Nat.zero_mod,Nat.zero_div]
  all_goals
    change _=_
    unfold H at *
    grind

theorem run (t : Table) (x : Tape F) (dim : x.ix 1=N) (width : x.ix 5=w)
    (dir : D=x.ix (header t+5)+N) (h : Shape (layout t N w D x) (header t+8)) :
    let p := layout t N w D x
    ∃ y, Runs (cmd t) x y (cost p) ∧ Installed p (header t+8) N x y := by
  obtain ⟨z,e,u,v⟩ := start t x dim width dir
  obtain ⟨y,g,k⟩ := sweep h u v
  exact ⟨y,e.seq g,k⟩

#print axioms more
#print axioms sweep
#print axioms start
#print axioms run
end StencilCatalog
