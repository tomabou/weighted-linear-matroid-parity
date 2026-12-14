import StencilShearLane

/-! Descriptor-only positioning of the two factor streams and the
selector to be updated. The source selector points to its own axis by
the sparse guard, so its physical pointer can be copied directly. -/
namespace StencilShearPointer
open Lean.Grind StencilCode StencilDirectory StencilIndexState StencilShearScalar ParityMachine
open RollCode (Tape setI)
open TensorBlocks (Table)
open StencilPort (header)
open StencilRelink (Buffer)
open FiveStore (Store)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s : Store F} {t : Table} {p : Layout} {N w D d i j k : Nat} {col : Bool}

def stream (p : Layout) (col : Bool) (i k : Nat) :=
  if col then vcell p k i else urow p i+k
def owner (p : Layout) (col : Bool) (i : Nat) := if col then p.R+i else p.L+i
def weight (p : Layout) (col : Bool) (i : Nat) := if col then p.r+i else p.l+i

def fromSource (col : Bool) : List Atom :=
  if col then
    [.inc 20,.inc 20,.inc 20,.inc 20,.inc 20,.get 11 20,.inc 20,.get 14 20,.get 14 14]
  else [.get 11 20,.inc 20,.inc 20,.inc 20,.get 14 20,.get 14 14]

def fromTarget (col : Bool) : List Atom :=
  if col then
    [.inc 21,.inc 21,.inc 21,.inc 21,.get 16 21,.inc 21,.get 12 21,.inc 21,.get 15 21]
  else [.get 12 21,.inc 21,.get 16 21,.inc 21,.inc 21,.get 15 21]

def route : List Atom := [.mov 20 22,.mov 21 24]
def control : List Atom := [.set 10 2,.set 13 0]

structure Source (p : Layout) (col : Bool) (d : Nat) (x y : Tape F) : Prop where
  fixed : ∀ k, k≠11 → k≠14 → k≠20 → y.ix k=x.ix k
  mem : y.mem=x.mem
  src : y.ix 11=stream p col d 0
  code : y.ix 14=x.ix (owner p col d)

structure Target (p : Layout) (col : Bool) (i : Nat) (x y : Tape F) : Prop where
  fixed : ∀ k, k≠12 → k≠15 → k≠16 → k≠21 → y.ix k=x.ix k
  mem : y.mem=x.mem
  dst : y.ix 12=stream p col i 0
  ptr : y.ix 15=owner p col i
  val : y.ix 16=weight p col i

private theorem big {k : Nat} (h : 22≤k) : k≠11 ∧ k≠12 ∧ k≠14 ∧ k≠15 ∧ k≠16 ∧ k≠20 ∧ k≠21 :=
  by omega

set_option maxHeartbeats 1200000 in
theorem source (col : Bool) (a : Built p x) (hd : d<p.N) (key : x.ix 20=desc p d) :
    ∃ y, Runs (block (fromSource col)) x y 9 ∧ Source p col d x y := by
  have l := a.loL
  have r := a.loR
  have h : 22≤desc p d := by have := a.loD;unfold desc;omega
  have b0 := big h
  have b3 := big (show 22≤desc p d+3 by omega)
  have b5 := big (show 22≤desc p d+5 by omega)
  have b6 := big (show 22≤desc p d+6 by omega)
  have bl := big (show 22≤p.L+d by omega)
  have br := big (show 22≤p.R+d by omega)
  have g := a.nodes d hd
  refine ⟨_,(straight x _).mono (by cases col <;> decide),?_,?_,?_,?_⟩
  · intro k a b c
    cases col <;> simp [fromSource,after,act,setI,put,a,b,c]
  · cases col <;> rfl
  · cases col <;> simp [fromSource,after,act,setI,put,key,stream,vcell,b0,b5,g.u,g.v]
  cases col <;>
    simp [fromSource,after,act,setI,put,key,owner,b3,b6,bl,br,g.lp,g.rp]

set_option maxHeartbeats 1200000 in
theorem target (col : Bool) (a : Built p x) (hi : i<p.N) (key : x.ix 21=desc p i) :
    ∃ y, Runs (block (fromTarget col)) x y 9 ∧ Target p col i x y := by
  have h : 22≤desc p i := by have := a.loD;unfold desc;omega
  have b0 := big h
  have b1 := big (show 22≤desc p i+1 by omega)
  have b3 := big (show 22≤desc p i+3 by omega)
  have b4 := big (show 22≤desc p i+4 by omega)
  have b5 := big (show 22≤desc p i+5 by omega)
  have b6 := big (show 22≤desc p i+6 by omega)
  have g := a.nodes i hi
  refine ⟨_,(straight x _).mono (by cases col <;> decide),?_,?_,?_,?_,?_⟩
  · intro k a b c d
    cases col <;> simp [fromTarget,after,act,setI,put,a,b,c,d]
  · cases col <;> rfl
  · cases col <;> simp [fromTarget,after,act,setI,put,key,stream,vcell,b0,b5,g.u,g.v]
  · cases col <;> simp [fromTarget,after,act,setI,put,key,owner,b3,b6,g.lp,g.rp]
  cases col <;> simp [fromTarget,after,act,setI,put,key,weight,b1,b4,g.lc,g.rc]

structure Ready (p : Layout) (col : Bool) (d i : Nat) (x y : Tape F) : Prop where
  fixed : ∀ k, Saved k → y.ix k=x.ix k
  mem : y.mem=x.mem
  alpha : y.ix 10=2
  src : y.ix 11=stream p col d 0
  dst : y.ix 12=stream p col i 0
  count : y.ix 13=0
  code : y.ix 14=x.ix (owner p col d)
  ptr : y.ix 15=owner p col i
  val : y.ix 16=weight p col i

def cmd (t : Table) (col : Bool) :=
  (((block route ;;ₜ StencilRawRead.handles t) ;;ₜ block (fromSource col)) ;;ₜ
    block (fromTarget col)) ;;ₜ block control
def cost (t : Table) := (((2+(5*(header t+8)+5))+9)+9)+2

theorem run (col : Bool) (idx : Indexed t N w D x)
    (hd : d<N) (hi : i<N) (ld : x.ix 22=d) (li : x.ix 24=i) :
    ∃ y, Runs (cmd t col) x y (cost t) ∧ Ready (layout t N w D x) col d i x y := by
  let a := after x route
  have origin : Stable x a := by
    intro k h
    simp [a,route,after,act,setI,put,show k≠20 by omega,show k≠21 by omega]
  have a1 : a.ix 20=d := ld
  have a2 : a.ix 21=i := li
  obtain ⟨b,e,r,b1,b2⟩ := StencilRawRead.resolve (idx.keep origin).labels
    (by omega) (by omega)
  rw [a1] at b1
  rw [a2] at b2
  have fixed (k : Nat) (hk : Saved k) : b.ix k=x.ix k := by
    unfold Saved at hk
    by_cases eq : k=9
    · subst k;exact r.count
    exact (r.stable _ (by omega)).trans (origin _ (by omega))
  have db := persist idx.built (y:=b) (fun _ h => fixed _ (by unfold Saved;omega))
  obtain ⟨v,f,q⟩ := source col db hd b1
  have dv := persist db (y:=v) (fun _ h => q.fixed _ (by omega) (by omega) (by omega))
  obtain ⟨z,g,l⟩ := target col dv hi ((q.fixed _ (by decide) (by decide) (by decide)).trans b2)
  have lo : 22≤owner (layout t N w D x) col d := by
    have := idx.built.loL
    have := idx.built.loR
    unfold owner;split <;> omega
  refine ⟨_,((((straight x route).seq e).seq f).seq g).seq (straight z control),?_,
    l.mem.trans (q.mem.trans r.mem),rfl,?_,l.dst,rfl,?_,l.ptr,l.val⟩
  · intro k hk
    unfold Saved at hk
    simp only [control,after,act,setI,put,show k≠10 by omega,show k≠13 by omega,ite_false]
    exact (l.fixed _ (by omega) (by omega) (by omega) (by omega)).trans
      ((q.fixed _ (by omega) (by omega) (by omega)).trans (fixed _ hk))
  · exact (l.fixed _ (by decide) (by decide) (by decide) (by decide)).trans q.src
  exact (l.fixed _ (by decide) (by decide) (by decide) (by decide)).trans
    (q.code.trans (fixed _ (by unfold Saved;omega)))

#print axioms source
#print axioms target
#print axioms run
end StencilShearPointer
