import WordHighAtom
import WordFieldDirectCPU
namespace WordRAM.Native.Virtual.Feed
open Ordinary WordGram Lean.Grind
open WordRAM.Alias (Registry)
open WordWide (lit)
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open Low32 (Const)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1600000
variable {b f r w m i j n K s p N t l q : Nat} {ρ : Env b} {h g : Mem b}
  {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {H D J : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {L R : Nat→Nat} {V:Store} {M:Nat→Int}


def Plane (h:Mem b) (L R:Nat→Nat) (m t:Nat):=
  ∀i,m≤i→i<t→L i<m ∧ R i<m ∧
    get h .gram 26 i 0=L i ∧ get h .gram 26 i 1=R i

def Register (H:File b) (m t i:Nat):Prop:=
  Const H.env ∧ atReg H.env .hit m ∧ atReg H.env .terms t ∧ atReg H.env .old i

def leg (e:Expr):Expr:=.load .gram (lit 26) (.reg .old) e
def guard:Expr := .add (.add (.reg .terms) (.mul (.reg .scale) (.reg .old))) (.reg .scale)
def code (dest:Nat):List Code:=
  [.branch guard (.reg .labels) (dest+7),
   .compute false .outer (leg .zero),.compute false .inner (leg (.reg .labels)),
   .execute false write,.execute true write,
   .compute false .old (.add (.reg .old) (.reg .labels)),.ordinary (.jump dest)]

theorem stage (front tail:List Code) (pc:Small b front.length)
    (cfg:Register H m t i) (le:i≤t) :
    Tick C I (front++code front.length++tail) (atPC σ H front.length)
      (.step (atPC σ H (if i=t then front.length+7 else front.length+1))) 12:=by
  obtain ⟨cn,_,len,src⟩:=cfg
  let val:=(↑(t-i:Nat):Int)+ -1
  have ex:Eval H.main H.env guard val 7:=by
    have eq:((t-i:Nat):Int)=t+ -1*(i:Int):=by omega
    unfold val;rw [eq]
    have mult:=Eval.mul (h:=H.main) (var_read cn.neg) (var_read src) (src.small.down (by omega))
    have u:=Eval.add (var_read len) mult (len.small.down (by omega))
    exact .add u (var_read cn.neg) (by have s:=cn.space;have k:=len.small;unfold WordRAM.Fits;unfold Small at s k;omega)
  have a:Tick C I (front++code front.length++tail) (atPC σ H front.length)
      (chosen (go σ front.length) H val 1 (front.length+7)) 12:=by
    unfold Tick Native.fetch atPC
    change Do C I (go σ front.length) H ((front++code front.length++tail).getD (idx b front.length).val _) _ _
    have e:=WordBootCell.embedded front (code front.length) tail 0 (show 0<7 by decide)
    rw [Nat.add_zero] at e
    rw [idx_eq pc,e]
    exact .branch ex (var_read cn.one)
  have eq:chosen (go σ front.length) H val 1 (front.length+7)=
      .step (atPC σ H (if i=t then front.length+7 else front.length+1)):=by
    have eq:val<0 ↔ i=t:=by unfold val;omega
    unfold chosen atPC Ordinary.next go
    rw [idx_eq pc]
    by_cases u:i=t <;>simp [eq,u]
  rwa [eq] at a

theorem same (f:Nat→Nat) (i:Nat):assign f i (f i)=f:=by
  funext t;unfold assign;split <;>grind

theorem registry (reg:Registry h L R i m) (pos:0<i) (sm:Small b (i+1)) (fit:Small b m)
    (le:L i<m) (ri:R i<m):
    Registry (bindRow h i (L i) (R i)) L R (i+1) m:=by
  have a:=push reg pos sm fit le ri
  rw [same,same] at a;exact a

theorem one (front tail:List Code) (pc:Small b (front.length+6))
    (pos:0<m) (ls:m≤i) (lt:i<t) (p:StateOf H V M m r w K L R i) (cfg:Register H m t i)
    (src:Plane H.main L R m t):
    ∃D,Run C I (front++code front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D front.length)) 156 ∧ StateOf D V M m r w K L R (i+1) ∧
      Register D m t (i+1) ∧ D.main .gram=H.main .gram ∧ D.aux .gram=H.aux .gram ∧
      (∀a,a≠.inner→a≠.outer→a≠.old→D.env a=H.env a):=by
  have t₀:=stage (C:=C) (I:=I) (σ:=σ) front tail (pc.down (by omega)) cfg (by omega)
  rw [ite_eq_right (Nat.ne_of_lt lt)] at t₀
  obtain ⟨cn,dst,total,idx⟩:=cfg
  obtain ⟨li,ri,x,y⟩:=src i ls lt
  have ent (k:Nat) (hk:k<7):=WordBootCell.embedded front (code front.length) tail k hk
  have ok (k:Nat) (hk:k<7):=pc.down (show front.length+k≤front.length+6 by omega)
  let A:=save H .outer (L i)
  let B:=save A .inner (R i)
  let E:=B.save false (bindRow B.main i (L i) (R i))
  let Y:=E.save true (bindRow E.aux i (L i) (R i))
  let D:=save Y .old (i+1:Nat)
  have ex:Eval H.main H.env (leg .zero) (L i) 56:=by
    rw [←x];exact .load (cn.literal 26 (by decide)) (var_read idx) zero_read
  have ey:Eval A.main A.env (leg (.reg .labels)) (R i) 56:=by
    rw [←y]
    have c:Const A.env:=⟨cn.one,cn.neg,cn.space⟩
    exact .load (c.literal 26 (by decide)) (var_read (show atReg A.env .old i from idx)) (var_read c.one)
  have t₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.outer) (ok 1 (by decide)) (ent 1 (by decide)) ex ex.fits
  have t₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.inner) (ok 2 (by decide)) (ent 2 (by decide)) ey ey.fits
  have make (h:Mem b) : Exec h B.env write (bindRow h i (L i) (R i)) 10:=
    installs h idx (ownEnv H .outer ex.fits) (ownEnv A .inner ey.fits)
  have t₃:=Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=false) (c:=write)
    (ok 3 (by decide)) (ent 3 (by decide)) (make _)
  have t₄:=Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=E) (l:=true) (c:=write)
    (ok 4 (by decide)) (ent 4 (by decide)) (make _)
  have inc:Eval Y.main Y.env (.add (.reg .old) (.reg .labels)) (i+1:Nat) 3:=by
    rw [Int.natCast_add];exact .add (var_read (show atReg Y.env .old i from idx))
      (var_read (show atReg Y.env .labels 1 from cn.one)) (total.small.down (by omega))
  have t₅:=compAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (r:=.old) (ok 5 (by decide)) (ent 5 (by decide)) inc inc.fits
  have t₆:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dest:=front.length) pc (ent 6 (by decide))
  have tags:=registry p.tags (Nat.lt_of_lt_of_le pos ls) (total.small.down lt) dst.small li ri
  have aux:=registry p.aux (by omega) (total.small.down lt) dst.small li ri
  have same (h:Mem b):bindRow h i (L i) (R i) .gram=h .gram:=by
    funext x y z;simp [bindRow,put]
  have digit (h:Mem b):bindRow h i (L i) (R i) .digit=h .digit:=by
    funext x y z;simp [bindRow,put]
  have tb:=p.store
  refine ⟨D,.more t₀ (.more t₁ (.more t₂ (.more t₃ (.more t₄ (.more t₅ (.one t₆)))))),
    ⟨⟨tb.br,tb.bw,⟨?_,?_⟩,?_,tb.norm,tb.size⟩,tags,aux⟩,
    ⟨⟨cn.one,cn.neg,cn.space⟩,dst,total,ownEnv Y .old inc.fits⟩,same H.main,same H.aux,?_⟩
  · intro a ma x mx y my;unfold get;rw [show D.aux .digit=H.aux .digit from digit H.aux];exact tb.aux.digits _ ma _ mx _ my
  · intro a ma x mx y my;unfold get;rw [show D.aux .gram=H.aux .gram from same H.aux];exact tb.aux.matrix _ ma _ mx _ my
  · intro a ma;unfold get;rw [show D.main .digit=H.main .digit from digit H.main];exact tb.main _ ma
  intro a ha hb hc;simp [D,Y,E,B,A,save,File.save,bind,ha,hb,hc]


theorem fill (front tail:List Code) (pc:Small b (front.length+6))
    (pos:0<m) (ls:m≤i) (lt:i≤t) (p:StateOf H V M m r w K L R i) (cfg:Register H m t i)
    (src:Plane H.main L R m t):
    ∃D,Run C I (front++code front.length++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+7))) (12+156*(t-i)) ∧ StateOf D V M m r w K L R t ∧
      Register D m t t ∧ D.main .gram=H.main .gram ∧ D.aux .gram=H.aux .gram ∧
      (∀a,a≠.inner→a≠.outer→a≠.old→D.env a=H.env a):=by
  induction lt using Nat.decreasingInduction generalizing H with
  | self =>
    have a:=stage (C:=C) (I:=I) (σ:=σ) front tail (pc.down (by omega)) cfg (by omega)
    rw [ite_eq_left rfl] at a
    rw [Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    exact ⟨_,.one a,p,cfg,rfl,rfl,fun _ _ _ _=>rfl⟩
  | of_succ i lt ih =>
    obtain ⟨D,aa,s,d,gm,ga,e⟩:=one (C:=C) (I:=I) (σ:=σ) front tail pc pos ls lt p cfg src
    have next:Plane D.main L R m t:=by unfold Plane get;rw [gm];exact src
    obtain ⟨E,bb,tt,rr,em,ea,ee⟩:=ih (by omega) s d next
    rw [show 12+156*(t-i)=156+(12+156*(t-(i+1))) by omega]
    exact ⟨E,aa.append bb,tt,rr,em.trans gm,ea.trans ga,fun a x y z=>(ee a x y z).trans (e a x y z)⟩

#print axioms fill
end WordRAM.Native.Virtual.Feed
