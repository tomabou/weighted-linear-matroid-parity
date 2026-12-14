import PortSignCharges
/-! Initialize one identity link per label and preload the old column
prices into the new vector. All old labels may be sparse. -/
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

open PortGauge.Form (write writeRun)
open PortRefresh (twin twinRun scale)

def seedStep := write 28 1 ;;ₚ twin false ;;ₚ block [.inc 28,.inc 29]
def prep : List Atom := [.mov 27 40,.mov 28 23,.lit 29 0,.mov 12 42,.mov 13 41]
def seed := block prep ;;ₚ loop (.le 1 29) seedStep

theorem seedStepRun (sc : Scalars P) (u : Input F P) (lo : 49≤T) (dst : x.index 27=T)
    (before : x.index 12=U) (after₀ : x.index 13=D) (gap : U+2≤D) :
    ∃y,Runs sc u seedStep x y 12 ∧ Delta x y T (T+1) D (D+2) ∧
      y.index 27=T+1 ∧ y.index 28=x.index 28+1 ∧ y.index 29=x.index 29+1 ∧
      y.index 12=U+2 ∧ y.index 13=D+2 ∧
      y.index T=x.index 28 ∧ y.index 35=x.index 35 ∧ value y D=value x U := by
  obtain ⟨z,p,h,d,r,j⟩ := writeRun sc u 28 1 dst lo
  obtain ⟨v,c,a⟩ := twinRun sc u false ((j _ (by decide) (by omega)).trans before)
    ((j _ (by decide) (by omega)).trans after₀) (.inl gap)
  let y := after sc v [.inc 28,.inc 29]
  have e : Runs sc u (block [.inc 28,.inc 29]) v y 2 := straight sc u v _
  have keep (i : Nat) (m : i=28 ∨ i=29) : v.index i=x.index i :=
    (a.keep i (by omega) (by omega)).trans (j _ (by omega) (by omega))
  refine ⟨y,p.seq (c.seq e),⟨?_,?_,a.field.trans h.field,a.res.trans h.result⟩,
    (a.keep 27 (by decide) (by decide)).trans d,congrArg (·+1) (keep _ (by decide)),
    congrArg (·+1) (keep _ (by decide)),a.src,a.dst,?_,(a.keep 35 (by decide) (by decide)).trans (j _ (by decide) (by omega)),?_⟩
  · intro i g k
    simp only [y,after,act]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),a.keep _ (by omega) (by omega),
      j _ (by omega) (by omega)]
  · exact fun i b=>(a.vals i b).trans (congrFun h.val _)
  · simp only [y,after,act]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),a.keep _ (by omega) (by omega),r]
  have eq : value v D=value z U := a.copy
  rw [eq.trans (show value z U=value x U by rw [value,h.val];rfl) |>.symm]
  rfl

structure Source (x y : Ctrl F P) (N T D U i : Nat) : Prop where
  diff : Delta x y (T+N) (T+N+i) D (D+2*i)
  dst : y.index 27=T+N+i
  ptr : y.index 28=T+i
  count : y.index 29=i
  input : y.index 12=U+2*i
  output : y.index 13=D+2*i
  refs : ∀j<i,y.index (T+N+j)=T+j
  vals : ∀j<i,raw y D j=raw x U j

theorem seedRun (sc : Scalars P) (u : Input F P) (m : Tuned x N T D U) :
    ∃y,Runs sc u seed x y (5+(N*14+1)) ∧ Change x y T D N ∧
      Links y N T id ∧ Vector y N D (raw x U) := by
  let v := after sc x prep
  have a : Runs sc u (block prep) x v 5 := straight sc u x _
  let I (i : Nat) (y : Ctrl F P) := Source x y N T D U i
  have init : I 0 v := by
    refine ⟨⟨?_,fun _ _=>rfl,rfl,rfl⟩,m.i₁,m.i₀,rfl,m.src,m.out,
      fun _ h=>False.elim (by omega),fun _ h=>False.elim (by omega)⟩
    intro i h _
    simp only [v,prep,after,act];repeat rw [set_ne _ _ (by omega)]
  have lo := m.low
  have sep := m.sep
  have go (i : Nat) (hi : i<N) (y : Ctrl F P) (p : I i y) :
      ¬test y (.le 1 29) ∧ ∃z,Runs sc u seedStep y z 12 ∧ I (i+1) z := by
    have size := (p.diff.ix 1 (by omega) (by omega)).trans m.n
    obtain ⟨z,r,h,d,s,c,b,t,u₀,_,w⟩ := seedStepRun sc u (by omega) p.dst p.input p.output (by omega)
    refine ⟨by rw [test,size,p.count];omega,z,r,?_,d,by rw [s,p.ptr];omega,
      by rw [c,p.count],by rw [b];omega,by rw [t];omega,?_,?_⟩
    · rw [Nat.mul_succ];exact p.diff.append h (by omega) (by omega) (by omega) (by omega)
    · intro j hj
      by_cases e : j=i
      · subst j;exact u₀.trans p.ptr
      rw [h.ix _ (by omega) (by omega),p.refs _ (by omega)]
    intro j hj
    by_cases e : j=i
    · subst j; exact w.trans (p.diff.key (by omega))
    rw [h.price (by omega),p.vals _ (by omega)]
  have endAt (y : Ctrl F P) (p : I N y) : test y (.le 1 29) := by
    rw [test,p.diff.ix 1 (by omega) (by omega),m.n,p.count];exact Nat.le_refl _
  obtain ⟨y,c,k⟩ := iterate I init go endAt
  exact ⟨y,a.seq c,k.diff.enlarge (by omega) (by omega) (by omega) (by omega),k.refs,k.vals⟩

#print axioms seedStepRun
#print axioms seedRun

end PortSignInstall
