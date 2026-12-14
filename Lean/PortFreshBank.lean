import PortFreshPairs
import PortRosterAddress
import PortChartMoreRoom

/-!
The free queue lies after the persistent slot classes and before the
first aligned column cache. One raw index word per future pair plus
the read cursor. Its payload is the even slot itself, not an ordinal.
Proving the legacy caller frame once permits nested physical calls.
-/
namespace PortFreshBank
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (quota queue clear)
open ParityPriceDigits (count)
open StencilPort (header)
open TensorBlocks (Table)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j p n : Nat} {R C xs : List Nat} {r : Roster}

def base (t : Table) (u : Input F P) := extent t u+physical u.n
def cap (u : Input F P) := quota (lines u.m u.n)
def top (t : Table) (u : Input F P) := base t u+1+cap u

structure Space (t : Table) (u : Input F P) (x : Ctrl F P) : Prop extends Layout t u x where
  rank : x.index (archive t u.n+5)=u.m
  high : top t u≤x.index (header t+1)
  even : u.m%2=0
  legal : 0<u.m ∧ u.m≤u.n

theorem before (t : Table) (u : Input F P) :
    49≤header t ∧ header t+1<archive t u.n ∧ archive t u.n+6≤base t u ∧
    queueBase t u≤base t u ∧ positions t u≤base t u := by
  have := StencilPivotWindow.ceiling t
  unfold base extent positions queueBase flags archive
  omega

theorem available (u : Input F P) (e : u.m%2=0) : cap u=6*count u +6*u.m := by
  unfold cap quota lines count Input.n
  omega

section
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem job (D : Job F P) (ht : D.header=header t) :
    top t D.u+247≤D.base := by
  have enough := D.tripleRoom ht
  unfold top base cap quota lines physical
  unfold Job.N PortController.span at enough
  omega

theorem firstRoom {D : Job F P} (ht : D.header=header t)
    (m : Manifest t D.u D.d x) (dim : x.index (header t)=D.N)
    (lim : x.index (header t+1)=D.base) : Space t D.u x := by
  have h := job D ht
  unfold top at h
  have n := D.cap
  refine ⟨⟨dim,m.pairs,by omega,?_⟩,m.rank,?_,D.even,D.legal.1,D.legal.2.1⟩
  · change base t D.u≤_
    omega
  unfold top
  omega
end

structure Frame (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  same : ∀ i, (i<10 ∨ 23<i) → (i<base t u ∨ top t u≤i) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Frame.low (h : Frame t u x y) (i : Nat) (lo : i<10 ∨ 23<i) (hi : i<base t u) :
    y.index i=x.index i := h.same _ lo (.inl hi)

theorem Frame.refl (t : Table) (u : Input F P) (x : Ctrl F P) : Frame t u x x :=
  ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩

theorem Frame.trans (h : Frame t u x y) (k : Frame t u y z) : Frame t u x z :=
  ⟨fun i lo hi=>(k.same i lo hi).trans (h.same i lo hi),k.field.trans h.field,
    k.val.trans h.val,k.res.trans h.res⟩

theorem Frame.scratch (t : Table) (u : Input F P) {l h : Nat}
    (lo : 10≤l) (hi : h≤23) (q : Untouched x y l h) : Frame t u x y :=
  ⟨fun _ a _=>q.same _ (by omega),q.field,q.val,q.res⟩

theorem Frame.space (h : Frame t u x y) (lay : Space t u x) : Space t u y := by
  have b := before t u
  have topEq := h.low (header t+1) (by omega) (by omega)
  exact ⟨⟨(h.low _ (by omega) (by omega)).trans lay.dim,
    (h.low _ (by omega) (by omega)).trans lay.pairs,lay.small,by rw [topEq];exact lay.room⟩,
    (h.low _ (by omega) (by omega)).trans lay.rank,by rw [topEq];exact lay.high,
    lay.even,lay.legal⟩

theorem Frame.manifest (h : Frame t u x y) (m : Manifest t u d x) : Manifest t u d y := by
  have b := before t u
  apply m.move
  intro i lo hi
  unfold flags at hi
  exact h.low i (by omega) (by omega)

theorem Frame.tracks {L : Labels} (h : Frame t u x y) (m : Tracks t u L x) :
    Tracks t u L y := by
  have b := before t u
  have a : flags t u.n+count u=queueBase t u := rfl
  have e : positions t u+count u+physical u.n=base t u := rfl
  have lo : 49<flags t u.n := by unfold flags;omega
  have hi : flags t u.n≤positions t u := by unfold positions queueBase;omega
  apply m.move <;> intro i p <;> exact h.low _ (by omega) (by omega)

theorem Frame.encoded (h : Frame t u x y) (m : Encoded t u r x) : Encoded t u r y := by
  have b := PortRoster.bounds t u
  intro i hi
  exact (h.low _ (by omega) (by unfold base physical;omega)).trans (m i hi)

theorem Frame.buffer [Field F] {s : FiveStore.Store F} {w : Nat} (h : Frame t u x y)
    (lay : Space t u x)
    (b : StencilRelink.Buffer t s (64*u.n) w (StencilStartup.directory t u.n) (tape x)) :
    StencilRelink.Buffer t s (64*u.n) w (StencilStartup.directory t u.n) (tape y) := by
  apply StencilPivotWindow.keep b
  · intro i hi
    have k := before t u
    have q := (PortRoster.regions t u).terminal
    have high := lay.high
    have more : base t u≤top t u := by unfold top;omega
    change i<7 ∨ i=9 ∨ (header t≤i ∧ i<StencilPivotCursor.key
      (StencilStartup.directory t u.n) (64*u.n)) ∨ x.index (header t+1)≤i at hi
    exact h.same _ (by omega) (by omega)
  intro i _
  exact congrFun h.field _

def Words (x : Ctrl F P) (p : Nat) (xs : List Nat) :=
  ∀ j i, xs[j]?=some i → x.index (p+j)=2*i

structure Stored (t : Table) (u : Input F P) (x : Ctrl F P) (xs : List Nat) : Prop where
  low : base t u<x.index (base t u)
  fit : x.index (base t u)+xs.length≤top t u
  entries : Words x (x.index (base t u)) xs

theorem Stored.keep (h : Stored t u x xs)
    (same : ∀ i, base t u≤i → i<top t u → y.index i=x.index i) : Stored t u y xs := by
  have eq := same (base t u) (Nat.le_refl _) (by unfold top;omega)
  refine ⟨by rw [eq];exact h.low,by rw [eq];exact h.fit,?_⟩
  intro j i a
  have reach := List.getElem?_eq_some_iff.mp a
  obtain ⟨lt,_⟩ := reach
  have l := h.low
  have hi := h.fit
  rw [eq,same _ (by omega) (by omega)]
  exact h.entries j i a

#print axioms firstRoom
#print axioms Frame.buffer
#print axioms Stored.keep
end PortFreshBank
