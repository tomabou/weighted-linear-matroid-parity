import BitmapPack
import StencilPivotFetch
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Decode the start of the bitmap from the protected owner pointer,
N and the archived logical pair count. No absolute address is an input
to this routine. The only index arithmetic is copying and incrementing. -/
namespace BitmapLocate
open Lean.Grind StencilCode StencilPivotCursor StencilPivotFetch StencilPort
  ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {t : Table}
  {s : Store F} {N w D r p k : Nat}

structure Fixed (x y : Tape F) : Prop where
  keep : ∀ i, i<10 ∨ 12≤i → y.ix i=x.ix i
  mem : y.mem=x.mem

omit [Field F] [DecidableEq F] in
theorem Fixed.trans (a : Fixed x y) (b : Fixed y z) : Fixed x z :=
  ⟨fun _ h => (b.keep _ h).trans (a.keep _ h),b.mem.trans a.mem⟩

theorem find (b : Buffer t s N w D x) :
    ∃ y, Runs (locate t) x y (1+(N*(10+3)+2)) ∧ Fixed x y ∧ y.ix 10=key D N := by
  let z := act x (.mov 10 (header t+5))
  obtain ⟨y,⟨j,g,l⟩,q⟩ := RollTally.run z (by decide : 10≠4) (by decide : 1≠4) (by decide) 10
  have n : z.ix 1=N := b.live.factors.dim
  have r : z.ix 10=x.ix (header t+5) := rfl
  have ptr := b.ptr
  rw [n] at q l
  refine ⟨y,(Runs.atom x (.mov 10 (header t+5))).seq ⟨_,.part g,l⟩,⟨?_,q.mem⟩,?_⟩
  · intro k h
    by_cases e : k=4
    · subst k;exact q.cursor.trans b.live.factors.rows.symm
    rw [q.fixed _ e (by omega)]
    simp [z,act,setI,put,show k≠10 by omega]
  rw [q.acc,r]
  unfold key;omega

def openOps : List Atom := [.inc 10,.inc 10,.inc 10,.get 11 10,
  .inc 10,.inc 10,.inc 10,.inc 10,.inc 10]
def count : Cmd := .loop 12 11 (block [.inc 10,.inc 12])
def seek (t : Table) := locate t ;;ₜ block openOps ;;ₜ .atom (.set 12 0) ;;ₜ count
def fee (N r : Nat) := 13*N+4*r+14

structure Output (x y : Tape F) (p : Nat) : Prop where
  keep : ∀ i, i<10 ∨ 13≤i → y.ix i=x.ix i
  mem : y.mem=x.mem
  cursor : y.ix 10=p

theorem run (b : Buffer t s N w D x) (pairs : x.ix (key D N+3)=r) :
    ∃ y, Runs (seek t) x y (fee N r) ∧ Output x y (key D N+8+r) := by
  obtain ⟨z,g,h,atK⟩ := find b
  have lo := StencilPivotCursor.floor b
  let a := after z openOps
  let u := act a (.set 12 0)
  have n : u.ix 11=r := by
    simp [u,a,openOps,after,act,setI,put,atK,show key D N+3≠10 by omega,h.keep _ (by omega :
      key D N+3<10 ∨ 12≤key D N+3),pairs]
  have p : u.ix 10=key D N+8 := by simp [u,a,openOps,after,act,setI,put,atK]
  let I := fun i (v : Tape F) => v.ix 10=key D N+8+i ∧ v.ix 11=r ∧ v.ix 12=i ∧
    (∀ j, j<10 ∨ 13≤j → v.ix j=x.ix j) ∧ v.mem=x.mem
  have start : I 0 u := by
    refine ⟨p,n,rfl,?_,h.mem⟩
    intro j hj
    simp [u,a,openOps,after,act,setI,put,show j≠10 by omega,show j≠11 by omega,
      show j≠12 by omega,h.keep _ (by omega : j<10 ∨ 12≤j)]
  have next : ∀ i, i<r → ∀ v, I i v → v.ix 12<v.ix 11 ∧
      ∃ w, Runs (block [.inc 10,.inc 12]) v w 2 ∧ I (i+1) w := by
    intro i hi v s
    obtain ⟨l,g,d,f,m⟩ := s
    refine ⟨by omega,_,straight v [.inc 10,.inc 12],?_,g,?_,?_,m⟩
    · simp [after,act,setI,put,l,Nat.add_assoc]
    · simp [after,act,setI,put,d]
    intro j hj
    simp [after,act,setI,put,show j≠10 by omega,show j≠12 by omega,f j hj]
  obtain ⟨y,l,o⟩ := iterate I start next (fun _ h => Nat.le_of_eq (h.2.1.trans h.2.2.1.symm))
  refine ⟨y,(g.seq ((straight z openOps).seq ((Runs.atom a (.set 12 0)).seq l))).mono ?_,
    o.2.2.2.1,o.2.2.2.2,o.1⟩
  change 1+(N*(10+3)+2)+(9+(1+(r*(2+2)+1)))≤13*N+4*r+14
  omega

#print axioms find
#print axioms run
end BitmapLocate
