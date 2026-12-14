import PortChartGaugePolishFlags
import PortTwinHarvest
import PortRefreshMove

/-! Frame and cursor for sign installation.  The only mutable high index interval
is [T,T+2*N); all prices are written straight into the new D-vector. -/
namespace PortSignInstall
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortGauge.Deck (value)
open PortGauge.Cache (raw)
open PortChart.Replay (Untouched hop hopRun jumped)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {g : Nat→Nat} {s : Nat→Bool} {f : Nat→Lex P} {ks ys xs : List Nat}
structure Delta (x y : Ctrl F P) (L H W V : Nat) : Prop where
  ix : ∀i, (i<10 ∨ 14≤i ∧ i<27 ∨ 40≤i) → (i<L ∨ H≤i) → y.index i=x.index i
  val : ∀i, i<W ∨ V≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem Delta.self (x : Ctrl F P) (L H W V : Nat) : Delta x x L H W V :=
  ⟨fun _ _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩

theorem Delta.trans (a : Delta x y L H W V) (b : Delta y z L H W V) :
    Delta x z L H W V :=
  ⟨fun i l h=>(b.ix i l h).trans (a.ix i l h),fun i h=>(b.val i h).trans (a.val i h),
    b.field.trans a.field,b.res.trans a.res⟩

theorem Delta.enlarge (a : Delta x y L H W V) (li : T≤L) (hi : H≤T+2*N)
    (lw : D≤W) (hw : V≤D+2*N) : Delta x y T (T+2*N) D (D+2*N) :=
  ⟨fun i l _=>a.ix i l (by omega),fun i _=>a.val i (by omega),a.field,a.res⟩

theorem Delta.append (a : Delta x y L M W U) (b : Delta y z M H U V)
    (li : L≤M) (hi : M≤H) (lw : W≤U) (hw : U≤V) : Delta x z L H W V :=
  ⟨fun i l _=>(b.ix i l (by omega)).trans (a.ix i l (by omega)),
    fun i _=>(b.val i (by omega)).trans (a.val i (by omega)),b.field.trans a.field,b.res.trans a.res⟩

theorem Delta.key (a : Delta x y L H W V) (away : j+2≤W ∨ V≤j) :
    value y j=value x j := by
  unfold value
  rw [a.val j (by omega),a.val (j+1) (by omega)]

theorem Delta.price (a : Delta x y L H W V) (away : D+2*i+2≤W ∨ V≤D+2*i) :
    raw y D i=raw x D i := a.key away

abbrev Change (x y : Ctrl F P) (T D N : Nat) := Delta x y T (T+2*N) D (D+2*N)

structure Tuned (x : Ctrl F P) (N T D U : Nat) : Prop where
  n : x.index 1=N
  i₀ : x.index 23=T
  i₁ : x.index 40=T+N
  out : x.index 41=D
  src : x.index 42=U
  low : 49≤T
  sep : U+2*N≤D

theorem Tuned.next (m : Tuned x N T D U) (f : Change x y T D N) :
    Tuned y N T D U := by
  have := m.low
  exact ⟨(f.ix 1 (by omega) (by omega)).trans m.n,(f.ix 23 (by omega) (by omega)).trans m.i₀,
    (f.ix 40 (by omega) (by omega)).trans m.i₁,(f.ix 41 (by omega) (by omega)).trans m.out,
    (f.ix 42 (by omega) (by omega)).trans m.src,m.low,m.sep⟩

def Links (x : Ctrl F P) (N T : Nat) (g : Nat→Nat) :=
  ∀i<N,x.index (T+N+i)=T+g i

def Bounded (N : Nat) (g : Nat→Nat) := ∀i<N,g i<N

def Vector (x : Ctrl F P) (N D : Nat) (f : Nat→Lex P) :=
  ∀i<N,raw x D i=f i

theorem Links.keep (h : Links x N T g) (m : Delta x y L H W V)
    (lo : 49≤T) (endAt : H≤T+N) : Links y N T g :=
  fun i e=>(m.ix _ (by omega) (by omega)).trans (h i e)

#print axioms Delta.self
#print axioms Delta.trans
#print axioms Delta.enlarge
#print axioms Delta.append
#print axioms Delta.key
#print axioms Delta.price
#print axioms Tuned.next
#print axioms Links.keep

end PortSignInstall
