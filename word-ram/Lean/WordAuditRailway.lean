import WordAuditBeacon
import WordAuditRail
import WordAuditBand
import WordAuditCycle
namespace WordRAM.Native.Low32.Flat.Shuttle
open WordWide (lit)
open Ordinary Lean.Grind Freeze
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [DecidableEq F] {b f i n d r j k l:Nat}
  {C:Codec F f} {I:InputROM b f} {σ:State b f} {code:List Code} {h old a y:Mem b} {ρ:Env b}
open Probe (Lines)
variable {pc q cost:Nat} {S U V:File b}

variable {name:Nat→Nat} {xs:List Nat} {N:Nat}

def quiet (a:Bank) (j:Nat) :=
  a=.gram ∨ a=.digit ∨ a=.label ∧ j=1 ∨ a=.coeff ∧ (j=3 ∨ j=4)

structure Map (h old a:Mem b) (N d k n:Nat) (xs:List Nat) (name:Nat→Nat) : Prop where
  silent:∀q i j l,Small b j→quiet q j→get a q i j l=get old q i j l
  tip:get a .label d 2 1=k
  masks:∀i<N,i∈xs→get a .label (name i) 5 d=get h .gram 7 d (i+1) ∧
    get a .coeff (name i) 5 d=get h .gram 15 d (i+1)
  direct:∀i<n,get a .coeff i 1 0=Band.coeff h i ∧ get a .coeff i 2 d=Band.flag h d (2*i)
  marked:∀i<2*n,get a .label i 4 d=Band.flag h d i

theorem glue (sm:Small b 66) (sd:Small b d) (sk:Small b k)
    (record:Inscribed h (anchor old d k) a d xs name N)
    (raw:Band.Values h a y d n) :
    Map h old y N d k n xs name := by
  have bkeep (q:Bank) (i j l:Nat) (sj:Small b j)
      (ok:¬((q=.coeff ∧ (j=1 ∨ j=2)) ∨ (q=.label ∧ j=4))) :
      get y q i j l=get a q i j l:=by
    unfold WordRAM.get
    by_cases eq:y q (idx b i) (idx b j) (idx b l)=a q (idx b i) (idx b j) (idx b l)
    · rw [eq]
    have x:=raw.frame _ _ _ _ eq
    rw [idx_eq sj] at x
    exact False.elim (ok x)
  have akeep (q:Bank) (i j l:Nat) (sj:Small b j)
      (ok:¬((q=.label ∨ q=.coeff) ∧ j=5)) :
      get a q i j l=get (anchor old d k) q i j l:=by
    unfold WordRAM.get
    by_cases eq:a q (idx b i) (idx b j) (idx b l)=anchor old d k q (idx b i) (idx b j) (idx b l)
    · rw [eq]
    obtain ⟨z,w,_⟩:=record.frame _ _ _ _ eq
    exact False.elim (ok ⟨z,(idx_eq sj).symm.trans w⟩)
  refine ⟨?_,?_,?_,raw.direct,raw.marked⟩
  · intro q i j l sj ok
    rw [bkeep q i j l sj (by unfold quiet at ok;grind),akeep q i j l sj (by unfold quiet at ok;grind)]
    have ne:¬ (q=.label ∧ (idx b i).val=d ∧ (idx b j).val=2 ∧ (idx b l).val=1):=by
      rw [idx_eq sj];unfold quiet at ok;grind
    simp only [anchor,WordRAM.get,put,ite_eq_right ne]
  · have two:=sm.down (by decide:2≤66)
    rw [bkeep _ _ _ _ two (by decide),akeep _ _ _ _ two (by decide)]
    exact written sd two (sm.down (by decide)) (nat_fits sk)
  intro i lt mi
  have five:=sm.down (by decide:5≤66)
  rw [bkeep .label _ _ _ five (by decide),bkeep .coeff _ _ _ five (by decide)]
  exact record.record _ lt mi

def change : List Code := [.capture .width (.reg 15)]
def full (pc:Nat) := prime ++ (shuttle card (pc+6) ++ (change ++ shuttle Band.fork (pc+16)))
def fee (N n:Nat) := 108+(11+230*N)+3+(11+190*n)

open Probe (index)
open WordAudit.Foreign.Notify (segments)
theorem build (r:Near S.main N xs name) (p:Apex S.main d k)
    (L:Lines b pc (full pc) code) (space:Small b 66) (sk:Small b k) (lim:Small b (2*n))
    (child:index σ 17=d) (span:index σ 19=N) (cnt:index σ 15=n) :
    ∃U q,passage C I σ code pc 0 25 S U q ∧ U.main=S.main ∧
      Map S.main S.aux U.aux N d k n xs name ∧ q≤fee N n := by
  unfold full at L
  obtain ⟨l₀,tail⟩:=segments L
  obtain ⟨l₁,tail⟩:=segments tail
  obtain ⟨l₂,l₃⟩:=segments tail
  obtain ⟨A,w,init,ready,same,aux,le⟩:=launch (C:=C) (I:=I) l₀ p space child span
  obtain ⟨B,x,a,valid,first,mark,lx⟩:=panel (C:=C) (I:=I) (σ:=σ) (same.symm ▸ r) ready l₁
  have main:=first.trans same
  let D:=setReg B .width n
  have b₀:passage C I σ code (pc+15) 0 1 B D 3:=grab (reg:=.width) l₂ ⟨by decide,rfl⟩ cnt
  have seed:Ready D.env d n:=⟨⟨valid.one,valid.neg,valid.space⟩,valid.child,one_bound (lim.down (by omega))⟩
  obtain ⟨Y,v,t,_,last,bits,ly⟩:=Band.panel (C:=C) (I:=I) (σ:=σ) lim seed l₃
  rw [same,aux] at mark
  have e:D.main=S.main:=main
  rw [e] at bits
  have act:passage C I σ code pc 6 15 A B x:=a
  have adv:passage C I σ code pc 15 16 B D 3:=b₀
  have fin:passage C I σ code pc 16 25 D Y v:=t
  exact ⟨Y,_,((init.andThen act).andThen adv).andThen fin,last.trans e,
    glue space ready.child.small sk mark bits,by unfold fee;omega⟩

#print axioms build
end WordRAM.Native.Low32.Flat.Shuttle
