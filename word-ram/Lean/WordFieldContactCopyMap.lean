import WordFieldContactOrientation
import WordGaugePaint
import PortChartProxy

/-! Materialize the aliased logical slot map once. Unused cut
keys are assigned the actual default endpoint zero, not stale RAM. -/
namespace WordRAM.FieldCPU.ContactSeed.CopyMap
open WordRAM Native
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
set_option maxHeartbeats 1400000
set_option maxRecDepth 9500

def slot : Nat := 6

def mapVal (i : Reg) := Expr.load .gram (lit 31) (lit 6) (.reg i)
def resetBody := Cmd.store .gram (lit 31) (lit 6) (.reg .inner) (.reg .labels)
def idBody := Cmd.store .gram (lit 31) (lit 6) (.reg .inner) (.add (.reg .inner) (.reg .labels))
def initMap := Cmd.both (.loop .inner (.reg .terms) resetBody) (.loop .inner (.reg .seen) idBody)

variable {b N q j : Nat} {h z : Mem b} {ρ : Env b}

structure Keeps (h z : Mem b) : Prop where
  eq : ∀ a (x y t : Ix b), (a≠.gram ∨ x.val≠31 ∨ y.val≠slot) → z a x y t=h a x y t

theorem Keeps.refl (h : Mem b) : Keeps h h := ⟨fun _ _ _ _ _=>rfl⟩
theorem Keeps.trans {a h z : Mem b} (x : Keeps a h) (y : Keeps h z) : Keeps a z :=
  ⟨fun p s t r ne=>(y.eq p s t r ne).trans (x.eq p s t r ne)⟩

theorem putKeeps (j : Nat) (v : Int) : Keeps h (put h .gram 31 slot j v) :=
  ⟨fun _ _ _ _ p=>ite_eq_right (by grind)⟩

theorem readOwn (cfg : Const ρ) (a : Small b j) (f : Fits b v) :
    get (put h .gram 31 slot j v) .gram 31 slot j=v := by
  rw [read_put _ _ _ (cfg.space.down (by decide)) (cfg.space.down (by decide)) a _ _ _ f]
  simp

theorem readOther (cfg : Const ρ) (a : Small b j) {i : Nat} (neq : j≠i) (f : Fits b v) :
    get (put h .gram 31 slot i v) .gram 31 slot j=get h .gram 31 slot j := by
  rw [read_put _ _ _ (cfg.space.down (by decide)) (cfg.space.down (by decide)) a _ _ _ f,
    ite_eq_right (fun g=>neq g.2.2.2)]

theorem initializeRun (cfg : Const ρ) (dim : atReg ρ .terms N) (base : atReg ρ .seen q) (hq : q≤N) :
    ∃z,Exec h ρ initMap z ((4+N*82)+(4+q*84)) ∧ Keeps h z ∧
      ∀j<N,get z .gram 31 slot j=(if j<q then (j:Int)+1 else 1) := by
  obtain ⟨a,e,fr,old⟩:=GaugeClass.loop (c:=79) (i:=.inner) (body:=resetBody) (h:=h) dim
    (fun i z=>Keeps h z ∧ ∀j<i,get z .gram 31 slot j=1)
    ⟨.refl _,by intro j q;omega⟩ (by
    rintro i hi g ⟨fr,init⟩
    have c : Const (bind ρ .inner i) := ⟨cfg.one,cfg.neg,cfg.space⟩
    have p : atReg (bind ρ .inner i) .inner i := one_bound (dim.small.down (by omega))
    refine ⟨put g .gram 31 slot i 1,.store (c.literal 31 (by decide)) (c.literal 6 (by decide))
      (var_read p) (var_read c.one),fr.trans (putKeeps _ _),?_⟩
    intro j hj
    have sm := dim.small.down (show j≤N by omega)
    by_cases ji:j=i
    · subst j
      exact readOwn cfg sm cfg.one.fit
    rw [readOther cfg sm ji cfg.one.fit]
    exact init j (by omega))
  obtain ⟨z,r,k,done⟩:=GaugeClass.loop (c:=81) (i:=.inner) (body:=idBody) (h:=a) base
    (fun i z=>Keeps h z ∧ ∀j<N,get z .gram 31 slot j=(if j<i then (j:Int)+1 else 1))
    ⟨fr,by simpa using old⟩ (by
    rintro i hi g ⟨fr,init⟩
    have c : Const (bind ρ .inner i) := ⟨cfg.one,cfg.neg,cfg.space⟩
    have p : atReg (bind ρ .inner i) .inner i := one_bound (dim.small.down (by omega))
    have final : Fits b ((i:Int)+1) := by
      rw [←Int.natCast_succ]
      exact nat_fits (dim.small.down (by omega))
    refine ⟨put g .gram 31 slot i ((i:Int)+1),.store (c.literal 31 (by decide)) (c.literal 6 (by decide))
      (var_read p) (.add (var_read p) (var_read c.one) final),fr.trans (putKeeps _ _),?_⟩
    intro j hj
    have sm := dim.small.down (show j≤N by omega)
    by_cases ji:j=i
    · subst j
      rw [ite_eq_left (Nat.lt_succ_self _)]
      exact readOwn cfg sm final
    rw [readOther cfg sm ji final,init _ hj]
    by_cases he:j<i
    · rw [ite_eq_left he,ite_eq_left (by omega)]
    rw [ite_eq_right he,ite_eq_right (by omega)])
  exact ⟨z,.both e r,k,done⟩

#print axioms initializeRun
end WordRAM.FieldCPU.ContactSeed.CopyMap
