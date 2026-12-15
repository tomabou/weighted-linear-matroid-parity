import PortRosterPair
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A fixed decoder for a stream of raw event triples. Triple order
is physical row, physical column, then birth/retirement bit. Register
26 is the exclusive end. No read of a non-existent last word. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

namespace Roles
open PeelArray (Block)
variable {p k : Nat} {e : Notice} {r : Roster} {xs : List Notice}

def words : List Notice → List Nat
  | [] => []
  | a::as => a.row::a.col::a.add.toNat::words as

theorem length (xs : List Notice) : (words xs).length=3*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [words,List.length_cons,List.length_cons,List.length_cons,ih,List.length_cons];omega

structure Wide (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  keep : ∀ k, (k<10 ∨ 25<k) → (k<extent t u ∨ extent t u+64*u.n≤k) → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Wide.refl (t : Table) (u : Input F P) (x : Ctrl F P) : Wide t u x x :=
  ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩
theorem Wide.trans (f : Wide t u x y) (g : Wide t u y z) : Wide t u x z :=
  ⟨fun k l m=>(g.keep k l m).trans (f.keep k l m),g.field.trans f.field,
    g.val.trans f.val,g.res.trans f.res⟩
theorem Wide.scratch (f : Untouched x y 10 25) (t : Table) (u : Input F P) : Wide t u x y :=
  ⟨fun _ l _=>f.same _ l,f.field,f.val,f.res⟩
theorem Wide.ofSafe (f : Merge.Safe t u x y) : Wide t u x y :=
  ⟨fun _ l m=>f.keep _ (by omega) m,f.field,f.val,f.res⟩
theorem Wide.layout (f : Wide t u x y) (p : Layout t u x) : Layout t u y := by
  have := bounds t u
  have e : archive t u.n+1<queueBase t u := by unfold queueBase flags;omega
  have a : header t+1<archive t u.n := by unfold archive;omega
  exact ⟨(f.keep _ (by omega) (by omega)).trans p.dim,
    (f.keep _ (by omega) (by omega)).trans p.pairs,p.small,
    by rw [f.keep _ (by omega) (by omega)];exact p.room⟩

theorem Wide.bank (f : Wide t u x y) (l : queueBase t u≤k) (h : k<positions t u) :
    y.index k=x.index k := by
  have := bounds t u
  have := (regions t u).labels
  exact f.keep _ (by omega) (by omega)

theorem Wide.buffer [Field F] {s : FiveStore.Store F} {w : Nat} (f : Wide t u x y)
    (p : Layout t u x) (b : Buffer t s (64*u.n) w (directory t u.n) (tape x)) :
    Buffer t s (64*u.n) w (directory t u.n) (tape y) := by
  apply StencilPivotWindow.keep b
  · intro i h
    have := bounds t u
    have a := (regions t u).terminal
    have d : archive t u.n≤queueBase t u := by unfold queueBase flags;omega
    have k := p.room
    change i<7 ∨ i=9 ∨ (header t≤i ∧ i<StencilPivotCursor.key (directory t u.n) (64*u.n)) ∨
      x.index (header t+1)≤i at h
    exact f.keep _ (by omega) (by omega)
  intro i _
  exact congrFun f.field i

theorem Wide.tracks {L : Labels} (f : Wide t u x y) (h : Tracks t u L x) : Tracks t u L y := by
  have := bounds t u
  have a : header t+1<flags t u.n := by unfold flags archive;omega
  have b := (regions t u).flags
  have c := (regions t u).labels
  have d : queueBase t u≤positions t u := Nat.le_add_right _ _
  apply h.move <;> intro i l <;> exact f.keep _ (by omega) (by omega)

theorem Wide.manifest {d : Bid} (f : Wide t u x y) (h : Manifest t u d x) : Manifest t u d y := by
  apply h.move
  intro i l h
  have := bounds t u
  have a : header t+1<archive t u.n := by unfold archive;omega
  have b : flags t u.n≤queueBase t u := Nat.le_add_right _ _
  exact f.keep _ (by omega) (by omega)

def pop (k : Nat) := block [.get k 25,.inc 25]

structure Low (x y : Ctrl F P) (k : Nat) : Prop where
  same : ∀ i, i≠k → i≠25 → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def unpack := pop 22 ;;ₚ pop 23 ;;ₚ pop 24

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem popRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (k : Nat) (l : k<25) :
    ∃ y, Runs sc u (pop k) x y 2 ∧ Low x y k ∧
      y.index k=x.index (x.index 25) ∧ y.index 25=x.index 25+1 := by
  let v := setI x k (x.index (x.index 25))
  let y := setI v 25 (v.index 25+1)
  refine ⟨y,straight sc u x [.get k 25,.inc 25],⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i a b;unfold y v;rw [set_ne _ _ b,set_ne _ _ a]
  · unfold y v;rw [set_ne _ _ (by omega),set_eq]
  change v.index 25+1=_
  unfold v;rw [set_ne _ _ (by omega)]

theorem unpackRun (sc : Scalars P) (u : Input F P) (h : x.index 25=p) (big : 49<p)
    (a : Block x.index p (words (e::xs))) :
    ∃ y, Runs sc u unpack x y 6 ∧ Untouched x y 10 25 ∧ Args y e ∧ y.index 25=p+3 := by
  obtain ⟨v,f,l,first,r⟩ := popRun sc u x 22 (by decide)
  obtain ⟨w,g,m,second,s⟩ := popRun sc u v 23 (by decide)
  obtain ⟨y,k,n,third,b⟩ := popRun sc u w 24 (by decide)
  rw [words,Block,Block,Block] at a
  rw [h,a.1] at first
  rw [r,h,l.same _ (by omega) (by omega),a.2.1] at second
  rw [s,r,h,m.same _ (by omega) (by omega),l.same _ (by omega) (by omega),a.2.2.1] at third
  refine ⟨y,f.seq (g.seq k),⟨?_,n.field.trans (m.field.trans l.field),
    n.val.trans (m.val.trans l.val),n.res.trans (m.res.trans l.res)⟩,
    ⟨(n.same _ (by decide) (by decide)).trans ((m.same _ (by decide) (by decide)).trans first),
      (n.same _ (by decide) (by decide)).trans second,third⟩,by omega⟩
  intro i hi
  exact (n.same _ (by omega) (by omega)).trans
    ((m.same _ (by omega) (by omega)).trans (l.same _ (by omega) (by omega)))

#print axioms unpackRun
#print axioms Wide.buffer
#print axioms Wide.tracks
end Roles
end PortRoster
