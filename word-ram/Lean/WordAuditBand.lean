import WordAuditShuttle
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

namespace Band

def raw : Expr:=.add (.reg .ti) (.reg .ti)
def twin : Expr:=.add raw (.reg .labels)
def side : Expr:=.load .gram (lit 8) (lit 14) raw
def flip : Expr:=.test side (lit (-2)) (lit 2)
def first : Expr:=.load .gram (lit 7) (.reg .dig) twin
def last : Expr:=.load .gram (lit 7) (.reg .dig) (.add twin (.reg .labels))
def transfer : Cmd :=
  .both (.store .coeff (.reg .ti) (lit 1) .zero (.reg .outer))
  (.both (.store .coeff (.reg .ti) (lit 2) (.reg .dig) (.reg .inner))
  (.both (.store .label raw (lit 4) (.reg .dig) (.reg .inner))
    (.store .label twin (lit 4) (.reg .dig) (.reg .tj))))
def fork:Card:=⟨flip,first,last,.zero,transfer⟩
def coeff (h:Mem b) (i:Nat) : Int := if get h .gram 8 14 (2*i)=0 then -2 else 2
def flag (h:Mem b) (d i:Nat) := get h .gram 7 d (i+1)

def writeBand (h a:Mem b) (d i:Nat) :=
  let m:=put a .coeff i 1 0 (coeff h i)
  let y:=put m .coeff i 2 d (flag h d (2*i))
  let z:=put y .label (2*i) 4 d (flag h d (2*i))
  put z .label (2*i+1) 4 d (flag h d (2*i+1))

theorem raw_eval (s:Active ρ d n i) (lim:Small b (2*i+2)) :
    Eval h ρ raw (2*i:Nat) 3:=by
  rw [show 2*i=i+i by omega,Int.natCast_add]
  exact .add (var_read s.atI) (var_read s.atI) (by rw [←Int.natCast_add];exact nat_fits (lim.down (by omega)))

theorem twin_eval (s:Active ρ d n i) (lim:Small b (2*i+2)) :
    Eval h ρ twin (2*i+1:Nat) 5:=by
  have f:=nat_fits (lim.down (show 2*i+1≤2*i+2 by omega))
  rw [Int.natCast_add] at f ⊢
  exact .add (raw_eval s lim) (var_read s.one) f

theorem flip_eval (s:Active ρ d n i) (lim:Small b (2*i+2)) :
    Eval h ρ flip (coeff h i) 56:=by
  have r:Eval h ρ side (get h .gram 8 14 (2*i)) 50:=
    .load (s.literal 8 (by decide)) (s.literal 14 (by decide)) (raw_eval s lim)
  unfold coeff
  split
  next z =>rw [z] at r;exact .yes r (s.literal (-2) (by decide))
  next z =>exact .no r z (s.literal 2 (by decide))

theorem first_eval (s:Active ρ d n i) (lim:Small b (2*i+2)) :
    Eval h ρ first (flag h d (2*i)) 22:=
  .load (s.literal 7 (by decide)) (var_read s.child) (twin_eval s lim)

theorem last_eval (s:Active ρ d n i) (lim:Small b (2*i+2)) :
    Eval h ρ last (flag h d (2*i+1)) 24:=by
  have v:Eval h ρ (.add twin (.reg .labels)) (2*i+1+1:Nat) 7:=by
    rw [Int.natCast_add]
    exact .add (twin_eval s lim) (var_read s.one) (by unfold Small at lim;unfold Fits;omega)
  exact .load (s.literal 7 (by decide)) (var_read s.child) v

theorem work (s:Active ρ d n i) (lim:Small b (2*i+2)) :
    Leaves fork h a (writeBand h a d i) ρ 160 := by
  let v:=coeff h i
  let p:=flag h d (2*i)
  let x:=flag h d (2*i+1)
  let A:=bind ρ .outer v
  let B:=bind A .inner p
  let T:=bind B .tj x
  let E:=bind T .blk 0
  have sa:Active A d n i:=⟨⟨⟨s.one,s.neg,s.space⟩,s.child,s.amount⟩,s.atI⟩
  have sb:Active B d n i:=⟨⟨⟨s.one,s.neg,s.space⟩,s.child,s.amount⟩,s.atI⟩
  have st:Active E d n i:=⟨⟨⟨s.one,s.neg,s.space⟩,s.child,s.amount⟩,s.atI⟩
  have ev:=flip_eval (h:=h) s lim
  have ep:=first_eval (h:=h) sa lim
  have ex:=last_eval (h:=h) sb lim
  have stored (d':Reg) (a':Env b) (w:Int) (fit:Fits b w) :
      atReg (bind a' d' w) d' w:=by simp [atReg,bind,decode fit]
  have o:atReg E .outer v:=stored .outer ρ _ ev.fits
  have u:atReg E .inner p:=stored .inner A _ ep.fits
  have w:atReg E .tj x:=stored .tj B _ ex.fits
  have act:Exec a E transfer (writeBand h a d i) (7+(9+(15+17))):=
    .both (.store (var_read st.atI) (st.literal 1 (by decide)) zero_read (var_read o))
      (.both (.store (var_read st.atI) (st.literal 2 (by decide)) (var_read st.child) (var_read u))
      (.both (.store (raw_eval st lim) (st.literal 4 (by decide)) (var_read st.child) (var_read u))
        (.store (twin_eval st lim) (st.literal 4 (by decide)) (var_read st.child) (var_read w))))
  exact ⟨v,p,x,0,_,_,_,_,_,ev,ep,ex,.zero,act,by decide⟩


structure Values (h a y:Mem b) (d n:Nat) : Prop where
  frame:∀b i j k,y b i j k≠a b i j k→
    (b=.coeff ∧ (j.val=1 ∨ j.val=2)) ∨ (b=.label ∧ j.val=4)
  direct:∀i<n,get y .coeff i 1 0=coeff h i ∧ get y .coeff i 2 d=flag h d (2*i)
  marked:∀i<2*n,get y .label i 4 d=flag h d i

theorem retain (a h:Mem b) (d i:Nat) :
    ∀b x j k,writeBand h a d i b x j k≠a b x j k→
    (b=.coeff ∧ (j.val=1 ∨ j.val=2)) ∨ (b=.label ∧ j.val=4) := by
  intro q x j k ne
  unfold writeBand put at ne
  split at ne
  next yes=>exact .inr ⟨yes.1,yes.2.2.1⟩
  split at ne
  next yes=>exact .inr ⟨yes.1,yes.2.2.1⟩
  split at ne
  next yes=>exact .inl ⟨yes.1,.inr yes.2.2.1⟩
  split at ne
  next yes=>exact .inl ⟨yes.1,.inl yes.2.2.1⟩
  contradiction

theorem extend (s:Active ρ d n i) (lim:Small b (2*i+2)) (z:Values h old a d i) :
    Values h old (writeBand h a d i) d (i+1) := by
  have f:Fits b (coeff h i):=(flip_eval s lim).fits
  have q:Fits b (flag h d (2*i)):=(first_eval s lim).fits
  have t:Fits b (flag h d (2*i+1)):=(last_eval s lim).fits
  have l:=s.child.small
  refine ⟨?_,?_,?_⟩
  · intro b x j k ne
    by_cases eq:writeBand h a d i b x j k=a b x j k
    · exact z.frame _ _ _ _ (fun e=>ne (eq.trans e))
    exact retain a h d i _ _ _ _ eq
  · intro j bound
    have small:=lim.down (show j≤2*i+2 by omega)
    have one:=s.space.down (by decide:1≤66)
    have two:=s.space.down (by decide:2≤66)
    simp only [writeBand,read_put _ _ _ small one small_zero _ _ _ f,
      read_put _ _ _ small one small_zero _ _ _ q,read_put _ _ _ small one small_zero _ _ _ t,
      read_put _ _ _ small two l _ _ _ f,read_put _ _ _ small two l _ _ _ q,
      read_put _ _ _ small two l _ _ _ t]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bound) with before|same
    · simpa [show j≠i by omega] using z.direct _ before
    rw [same];simp
  intro j bound
  have small:=lim.down (show j≤2*i+2 by omega)
  have four:=s.space.down (by decide:4≤66)
  simp only [writeBand,read_put _ _ _ small four l _ _ _ f,
      read_put _ _ _ small four l _ _ _ q,read_put _ _ _ small four l _ _ _ t]
  rcases (show j<2*i ∨ j=2*i ∨ j=2*i+1 by omega) with before|rfl|rfl
  · simpa [show j≠2*i+1 by omega,show j≠2*i by omega] using z.marked _ before
  · simp
  · simp

theorem panel (lim:Small b (2*n)) (c:Ready S.env d n) (L:Lines b pc (shuttle fork pc) code) :
    ∃U q,passage C I σ code pc 0 9 S U q ∧ Ready U.env d n ∧ U.main=S.main ∧
      Values S.main S.aux U.aux d n ∧ q≤11+190*n := by
  refine sweep (cost:=160) (rel:=fun t a=>Values S.main S.aux a d t) L c ?_
    ⟨fun _ _ _ _ ne=>False.elim (ne rfl),fun _ z=>by omega,fun _ z=>by omega⟩
  intro i lt a ρ s z
  have sm:=lim.down (show 2*i+2≤2*n by omega)
  exact ⟨_,work s sm,extend s sm z⟩

#print axioms panel
end Band
end WordRAM.Native.Low32.Flat.Shuttle
