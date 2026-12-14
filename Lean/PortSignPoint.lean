import PortSignCopy
/-! A fresh label takes its linked old source, in unary time O(N). -/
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
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {w : Lex P}

def point := block [.mov 27 40,.mov 28 23,.mov 12 42,.mov 13 41] ;;ₚ
  hop 27 31 1 ;;ₚ hop 28 32 1 ;;ₚ hop 12 32 2 ;;ₚ hop 13 31 2

structure Aim (x y : Ctrl F P) (N T D U i r : Nat) : Prop where
  keep : ∀j,(j<10 ∨ 14≤j ∧ j<27 ∨ 28<j) → y.index j=x.index j
  field : y.field=x.field
  res : y.result=x.result
  val : y.value=x.value
  dst : y.index 27=T+N+i
  src : y.index 28=T+r
  from₀ : y.index 12=U+2*r
  to₀ : y.index 13=D+2*i

theorem pointRun (sc : Scalars P) (u : Input F P) (m : Tuned x N T D U)
    (dst : x.index 31=i) (src : x.index 32=r) (hi : i<N) (hr : r<N) :
    ∃ y,Runs sc u point x y (18*N+12) ∧ Aim x y N T D U i r := by
  let a := after sc x [.mov 27 40,.mov 28 23,.mov 12 42,.mov 13 41]
  have p : Runs sc u (block [.mov 27 40,.mov 28 23,.mov 12 42,.mov 13 41]) x a 4 :=
    straight sc u x _
  let b := jumped a 27 1 i
  let c := jumped b 28 1 r
  let d := jumped c 12 2 r
  let y := jumped d 13 2 i
  have p₁ : Runs sc u (hop 27 31 1) a b (i*4+2) := by
    have h : a.index 31=i := dst
    simpa only [h] using! hopRun sc u a 27 31 1 (by decide) (by decide) (by decide)
  have p₂ : Runs sc u (hop 28 32 1) b c (r*4+2) := by
    have h : b.index 32=r := src
    simpa only [h] using! hopRun sc u b 28 32 1 (by decide) (by decide) (by decide)
  have p₃ : Runs sc u (hop 12 32 2) c d (r*5+2) := by
    have h : c.index 32=r := src
    simpa only [h] using! hopRun sc u c 12 32 2 (by decide) (by decide) (by decide)
  have p₄ : Runs sc u (hop 13 31 2) d y (i*5+2) := by
    have h : d.index 31=i := dst
    simpa only [h] using! hopRun sc u d 13 31 2 (by decide) (by decide) (by decide)
  refine ⟨y,(p.seq (p₁.seq (p₂.seq (p₃.seq p₄)))).mono (by omega),?_,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · intro j e; simp only [y,d,c,b,a,jumped,after,act];repeat rw [set_ne _ _ (by omega)]
  · change x.index 40+i*1=_
    rw [m.i₁,Nat.mul_one]
  · change x.index 23+r*1=_
    rw [m.i₀,Nat.mul_one]
  · change x.index 42+r*2=_
    rw [m.src,Nat.mul_comm r]
  change x.index 41+i*2=_
  rw [m.out,Nat.mul_comm i]

def link := point ;;ₚ seedStep
def setSource (g : Nat→Nat) (i r j : Nat) := if j=i then r else g j

structure Linked (x : Ctrl F P) (N T D U : Nat) (g : Nat→Nat) : Prop where
  tune : Tuned x N T D U
  refs : Links x N T g
  bound : Bounded N g
  data : ∀i<N,raw x D i=raw x U (g i)

theorem linkRun (sc : Scalars P) (u : Input F P) (m : Linked x N T D U g)
    (dst : x.index 31=i) (src : x.index 32=r) (hi : i<N) (hr : r<N) :
    ∃ y,Runs sc u link x y (18*N+24) ∧ Change x y T D N ∧
      y.index 35=x.index 35 ∧ Linked y N T D U (setSource g i r) := by
  obtain ⟨z,p,h⟩ := pointRun sc u m.tune dst src hi hr
  have lo := m.tune.low
  have sep := m.tune.sep
  obtain ⟨y,k,e,_,_,_,_,_,ref,cursor,b⟩ :=
    seedStepRun sc u (by omega) h.dst h.from₀ h.to₀ (by omega)
  have a : Change x z T D N :=
    ⟨fun _ b _=>h.keep _ (by omega),fun _ _=>congrFun h.val _,h.field,h.res⟩
  have c := a.trans (e.enlarge (by omega) (by omega) (by omega) (by omega))
  have bound : Bounded N (setSource g i r) := by
    intro j hj
    unfold setSource;split
    · exact hr
    exact m.bound j hj
  refine ⟨y,(p.seq k).mono (by omega),c,cursor.trans (h.keep _ (by decide)),m.tune.next c,
    ?_,bound,?_⟩
  · intro j hj
    unfold setSource;split
    · subst j;exact ref.trans h.src
    rw [e.ix _ (by omega) (by omega),h.keep _ (by omega),m.refs _ hj]
  intro j hj
  have lim := bound _ hj
  rw [c.price (D:=U) (i:=setSource g i r j) (by omega)]
  unfold setSource;split
  · subst j;rw [raw,b,value,h.val];rfl
  rw [e.price (by omega),raw,value,h.val]
  exact m.data _ hj

#print axioms pointRun
#print axioms linkRun

end PortSignInstall
