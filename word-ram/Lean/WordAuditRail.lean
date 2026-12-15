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

def datum (j:Nat) := Expr.load .gram (lit 8) (lit j) (.reg .ti)
def sample (j:Nat) := Expr.load .gram (lit j) (.reg .dig) (advance .ti)

def both : Cmd := .both
  (.store .label (.reg .inner) (lit 5) (.reg .dig) (.reg .tj))
  (.store .coeff (.reg .inner) (lit 5) (.reg .dig) (.reg .blk))

def card : Card :=
  ⟨datum 3,datum 13,sample 7,sample 15,.loop .old (.reg .outer) both⟩

theorem read_datum (s:Active ρ d n i) (j:Nat) (m:j≤33) :
    Eval h ρ (datum j) (get h .gram 8 j i) (17+(1+2*j)+1+1):=by
  exact .load (s.literal 8 (by decide)) (s.literal j (by omega)) (var_read s.atI)

theorem read_sample (s:Active ρ d n i) (lt:i<n) (j:Nat) (m:j≤33) :
    Eval h ρ (sample j) (get h .gram j d (i+1)) ((1+2*j)+1+3+1):=by
  exact .load (p:=1+2*j) (q:=1) (r:=3) (s.literal j (by omega)) (var_read s.child)
    (Freeze.bump s.toConst s.atI (s.amount.small.down lt))

def pairWrite (a:Mem b) (m d:Nat) (x y:Int) :=
  put (put a .label m 5 d x) .coeff m 5 d y

theorem action (s:Active ρ d n i) (lt:i<n) 
    (ready:get h .gram 8 3 i=0 ∧ y=a ∨
      ∃m,Small b m ∧ get h .gram 8 3 i=1 ∧ get h .gram 8 13 i=m ∧
        y=pairWrite a m d (get h .gram 7 d (i+1)) (get h .gram 15 d (i+1))) :
    Leaves card h a y ρ 200 := by
  let v:=get h .gram 8 3 i
  let p:=get h .gram 8 13 i
  let x:=get h .gram 7 d (i+1)
  let z:=get h .gram 15 d (i+1)
  let A:=bind ρ .outer v
  let B:=bind A .inner p
  let T:=bind B .tj x
  let E:=bind T .blk z
  have sa:Active A d n i:=⟨⟨⟨s.one,s.neg,s.space⟩,s.child,s.amount⟩,s.atI⟩
  have sb:Active B d n i:=⟨⟨⟨s.one,s.neg,s.space⟩,s.child,s.amount⟩,s.atI⟩
  have st:Active T d n i:=⟨⟨⟨s.one,s.neg,s.space⟩,s.child,s.amount⟩,s.atI⟩
  have ev:=read_datum (h:=h) s 3 (by decide)
  have ep:=read_datum (h:=h) sa 13 (by decide)
  have ex:=read_sample (h:=h) sb lt 7 (by decide)
  have ez:=read_sample (h:=h) st lt 15 (by decide)
  have stored (d':Reg) (a':Env b) (w:Int) (fit:Fits b w) :
      atReg (bind a' d' w) d' w:=by simp [atReg,bind,decode fit]
  have o:atReg E .outer v:=stored .outer ρ _ ev.fits
  rcases ready with ⟨off,rfl⟩ | ⟨m,cap,on,eq,rfl⟩
  · have read:atReg E .outer (0:Nat):=Eq.trans o off
    exact ⟨v,p,x,z,_,_,_,_,_,ev,ep,ex,ez,.loop (var_read read) .start,by decide⟩
  have read:atReg E .outer (1:Nat):=Eq.trans o on
  let u:=bind E .old 0
  have sc:Const u:=⟨s.one,s.neg,s.space⟩
  have slot:atReg u .inner m:=by
    have atP:atReg u .inner p:=stored .inner A _ ep.fits
    exact eq ▸ atP
  have cut:atReg u .dig d:=s.child
  have first:atReg u .tj x:=stored .tj B _ ex.fits
  have second:atReg u .blk z:=stored .blk T _ ez.fits
  have writes:Exec a u both (pairWrite a m d x z) 30:=.both
    (.store (var_read slot) (sc.literal 5 (by decide)) (var_read cut) (var_read first))
    (.store (var_read slot) (sc.literal 5 (by decide)) (var_read cut) (var_read second))
  exact ⟨v,p,x,z,_,_,_,_,_,ev,ep,ex,ez,.loop (var_read read) (.step .start small_zero writes),by decide⟩


variable {name:Nat→Nat} {xs:List Nat}

structure Near (h:Mem b) (n:Nat) (xs:List Nat) (name:Nat→Nat) : Prop where
  alive:∀i<n,get h .gram 8 3 i=if i∈xs then 1 else 0
  fwd:∀i∈xs,get h .gram 8 13 i=name i
  valid:∀i∈xs,Small b (name i)
  inj:∀i∈xs,∀j∈xs,name i=name j→i=j

structure Inscribed (h old y:Mem b) (d:Nat) (xs:List Nat)
    (name:Nat→Nat) (n:Nat) : Prop where
  frame:∀a i j k,y a i j k≠old a i j k→
    (a=.label ∨ a=.coeff) ∧ j.val=5 ∧ k.val=d
  record:∀i<n,i∈xs→get y .label (name i) 5 d=get h .gram 7 d (i+1) ∧
    get y .coeff (name i) 5 d=get h .gram 15 d (i+1)

theorem inscription (r:Near h n xs name) (d:Nat) (old:Mem b) :
    Rule card n d 200 h (fun t u=>Inscribed h old u d xs name t) := by
  intro i lt a ρ s prev
  have alive:=r.alive _ lt
  by_cases live:i∈xs
  · rw [ite_eq_left live] at alive
    refine ⟨_,action s lt (.inr ⟨name i,r.valid _ live,alive,r.fwd _ live,rfl⟩),?_,?_⟩
    · intro q x z w ne
      by_cases on:(q=.label ∨ q=.coeff) ∧ z.val=5 ∧ w.val=d
      · exact on
      have bad (l:Bank) (m:l=.label ∨ l=.coeff) :
          ¬(q=l ∧ x.val=name i ∧ z.val=5 ∧ w.val=d):=by
        rintro ⟨rfl,_,j,k⟩
        exact on ⟨m,j,k⟩
      apply prev.frame
      simpa only [pairWrite,put,ite_eq_right (bad .coeff (.inr rfl)),ite_eq_right (bad .label (.inl rfl))] using ne
    intro j bound mj
    have sj:=r.valid _ mj
    have five:=s.space.down (by decide:5≤66)
    have dk:=s.child.small
    have ef:Fits b (get h .gram 7 d (i+1)):=(h .gram (idx b 7) (idx b d) (idx b (i+1))).property
    have pf:Fits b (get h .gram 15 d (i+1)):=(h .gram (idx b 15) (idx b d) (idx b (i+1))).property
    simp only [pairWrite,read_put _ _ _ sj five dk _ _ _ ef,read_put _ _ _ sj five dk _ _ _ pf]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bound) with before|same
    · have diff:name j≠name i:=fun e=>Nat.ne_of_lt before (r.inj _ mj _ live e)
      simpa [diff] using prev.record _ before mj
    rw [same];simp
  rw [ite_eq_right live] at alive
  refine ⟨a,action s lt (.inl ⟨alive,rfl⟩),prev.frame,?_⟩
  intro j hi m
  exact prev.record j (by by_cases e:j=i;exact False.elim (live (e ▸ m));omega) m

theorem panel (r:Near S.main n xs name) (c:Ready S.env d n) (L:Lines b pc (shuttle card pc) code) :
    ∃U q,passage C I σ code pc 0 9 S U q ∧ Ready U.env d n ∧ U.main=S.main ∧
      Inscribed S.main S.aux U.aux d xs name n ∧ q≤11+230*n :=
  sweep L c (inscription r d S.aux) ⟨fun _ _ _ _ ne=>False.elim (ne rfl),fun _ h=>by omega⟩

#print axioms panel
end WordRAM.Native.Low32.Flat.Shuttle
