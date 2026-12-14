import PortSignVector
/-! Raw membership bits for a single cut are mirrored once; all source
lookups in the subsequent signed vector pass then take constant time. -/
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

open PortGauge.Form (Patch write writeRun)
theorem patched (h : Patch x y L H) (W V : Nat) : Delta x y L H W V :=
  ⟨fun j e m=>h.ix j (by unfold PortGauge.Form.fixed;omega) m,
    fun _ _=>congrFun h.val _,h.field,h.result⟩

def emitBit := block [.get 30 29] ;;ₚ write 30 1 ;;ₚ block [.inc 28,.inc 29]

theorem emitRun (sc : Scalars P) (u : Input F P) (lo : 49≤T) (dst : x.index 27=T) :
    ∃y,Runs sc u emitBit x y 5 ∧ Patch x y T (T+1) ∧ y.index 27=T+1 ∧
      y.index 28=x.index 28+1 ∧ y.index 29=x.index 29+1 ∧
      y.index 35=x.index 35 ∧ y.index T=x.index (x.index 29) := by
  let z := setI x 30 (x.index (x.index 29))
  have a : Runs sc u (block [.get 30 29]) x z 1 := straight sc u x _
  obtain ⟨w,r,p,f,b,k⟩ := writeRun sc u 30 1 (x:=z) dst lo
  let y := after sc w [.inc 28,.inc 29]
  have c : Runs sc u (block [.inc 28,.inc 29]) w y 2 := straight sc u w _
  have g : Patch x z T (T+1) :=
    ⟨fun i h _=>set_ne _ _ (by unfold PortGauge.Form.fixed at h;omega),rfl,rfl,rfl⟩
  have h : Patch w y T (T+1) := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i m _
    simp only [y,after,act]
    unfold PortGauge.Form.fixed at m
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have keep (j : Nat) (m : j=28 ∨ j=29 ∨ j=35) : w.index j=x.index j :=
    (k _ (by omega) (by omega)).trans (set_ne _ _ (by omega))
  refine ⟨y,a.seq (r.seq c),g.trans (p.trans h),f,congrArg (·+1) (keep 28 (by decide)),
    congrArg (·+1) (keep 29 (by decide)),keep 35 (by decide),?_⟩
  simp only [y,after,act]; rw [set_ne _ _ (by omega),set_ne _ _ (by omega),b];rfl

def mirrorSetup : List Atom :=
  [.mov 27 23,.lit 28 0,.mov 29 35,.inc 29,.inc 29,.inc 29,.get 29 29]
def mirror := block mirrorSetup ;;ₚ loop (.le 1 28) emitBit

structure Bits (x y : Ctrl F P) (T R q i : Nat) (s : Nat→Bool) : Prop where
  patch : Patch x y T (T+i)
  dst : y.index 27=T+i
  count : y.index 28=i
  src : y.index 29=R+i
  key : y.index 35=q
  seen : ∀k<i,y.index (T+k)=(s k).toNat

theorem mirrorRun (sc : Scalars P) (u : Input F P) (m : Tuned x N T D U)
    (cur : x.index 35=q) (lo : T+2*N≤q) (loc : x.index (q+3)=R)
    (h : T+2*N≤R) (data : ∀i<N,x.index (R+i)=(s i).toNat) :
    ∃y,Runs sc u mirror x y (7+(N*7+1)) ∧ Patch x y T (T+N) ∧
      y.index 35=q ∧ ∀i<N,y.index (T+i)=(s i).toNat := by
  let v := after sc x mirrorSetup
  have p : Runs sc u (block mirrorSetup) x v 7 := straight sc u x _
  have low := m.low
  let I (i : Nat) (z : Ctrl F P) := Bits x z T R q i s
  have init : I 0 v := by
    refine ⟨⟨?_,rfl,rfl,rfl⟩,m.i₀,rfl,?_,cur,fun _ e=>False.elim (by omega)⟩
    · intro j b _
      simp only [v,mirrorSetup,after,act]
      unfold PortGauge.Form.fixed at b
      repeat rw [set_ne _ _ (by omega)]
    simp [v,mirrorSetup,after,act,setI,put,cur,show q+3≠27 by omega,
      show q+3≠28 by omega,show q+3≠29 by omega,loc]
  have go (i : Nat) (hi : i<N) (y : Ctrl F P) (a : I i y) :
      ¬test y (.le 1 28) ∧ ∃z,Runs sc u emitBit y z 5 ∧ I (i+1) z := by
    have tick := (a.patch.low (i:=1) low (by decide) (by decide)).trans m.n
    obtain ⟨z,r,g,b,c,d,k,e⟩ := emitRun sc u (by omega) a.dst
    refine ⟨by rw [test,tick,a.count];omega,z,r,a.patch.append g (by omega) (by omega),b,
      by rw [c,a.count],by rw [d,a.src];omega,k.trans a.key,?_⟩
    intro j hj
    by_cases eq : j=i
    · subst j;rw [e,a.src,a.patch.high (by omega) (by omega),data _ hi]
    rw [g.high (by omega) (by omega),a.seen _ (by omega)]
  have stop (y : Ctrl F P) (a : I N y) : test y (.le 1 28) := by
    rw [test,a.patch.low low (by decide) (by decide),m.n,a.count];exact Nat.le_refl _
  obtain ⟨y,b,k⟩ := iterate I init go stop
  exact ⟨y,p.seq b,k.patch,k.key,k.seen⟩

#print axioms patched
#print axioms emitRun
#print axioms mirrorRun

end PortSignInstall
