import WordBasisLaunch
import WordLinearRow
/-! Native dynamic operands. Each label and coefficient is evaluated
from live registers and the main file, then stored in both tapes. -/
namespace WordRAM.Native.Dynamic
open Ordinary ParityCode WordGram
open WordBootAuxCPU (atPC)
open WordBootGate (save sameEnv ownEnv)
open WordBootWeightAbs (compAt)
open WordWide (lit)
set_option maxHeartbeats 2000000

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f r w m i j n K s k p a : Nat}
  {H D B : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}
  {M : Nat→Int} {V : Store} {v : Coord→Int} {z : Int} {e d : Expr}
  {h : Mem b} {xs : Terms Nat} {es : List (Expr × Expr)}

structure Same (H D : File b) : Prop where
  tape : D.main .gram=H.main .gram
  data : D.main .digit=H.main .digit
  matrix : D.aux .gram=H.aux .gram
  digits : D.aux .digit=H.aux .digit
  env : ∀q,q≠.ti → q≠.tj → (D.env q).val=(H.env q).val

theorem Same.id (H : File b) : Same H H := ⟨rfl,rfl,rfl,rfl,fun _ _ _=>rfl⟩
theorem Same.trans (g : Same H D) (f : Same D B) : Same H B :=
  ⟨f.tape.trans g.tape, f.data.trans g.data, f.matrix.trans g.matrix,f.digits.trans g.digits,
   fun q x y=>(f.env q x y).trans (g.env q x y)⟩

theorem Same.const (p : Same H D) (u : Low32.Const H.env) : Low32.Const D.env :=
  ⟨(p.env .labels (by decide) (by decide)).trans u.one,(p.env .scale (by decide) (by decide)).trans u.neg,u.space⟩

theorem Same.table (p : Same H D) (u : TripleTable H V M m r w K) : TripleTable D V M m r w K := by
  refine ⟨(p.env .blocks (by decide) (by decide)).trans u.br,
    (p.env .width (by decide) (by decide)).trans u.bw,⟨?_,?_⟩,?_,u.norm,u.size⟩
  · intro t ht i hi j hj;unfold get;rw [p.digits];exact u.aux.digits _ ht _ hi _ hj
  · intro t ht i hi j hj;unfold get;rw [p.matrix];exact u.aux.matrix _ ht _ hi _ hj
  intro i hi;unfold get;rw [p.data];exact u.main _ hi

def Exact (H : File b) (e : Expr) (v : Int) :=
  ∀D,Same H D → ∃q,Eval D.main D.env e v q ∧ q≤100

def emit (k : Nat) := Cmd.both (.store .label (lit k) .zero .zero (.reg .ti))
  (.store .coeff (lit k) .zero .zero (.reg .tj))

def cell (k : Nat) (e d : Expr) : List Code :=
  [.compute false .ti e,.compute false .tj d,
   .execute false (emit k),.execute true (emit k)]

theorem store (c : Low32.Const H.env) (pos : k<7) (vi : atReg H.env .ti i) (vz : atReg H.env .tj z) :
    Exec h H.env (emit k) (place h k i z) (1+2*k+1+1+1+1+(1+2*k+1+1+1+1)) := by
  have addr (h : Mem b) : Eval h H.env (lit k) k (1+2*k) := by
    simpa only [Int.natAbs_natCast] using c.literal (h:=h) k (by omega)
  exact .both (.store (addr _) zero_read zero_read (var_read vi))
    (.store (addr _) zero_read zero_read (var_read vz))

theorem extend (p : Packed h m a xs) (ok : i<m) (good : z.natAbs≤a)
    (len : Small b xs.length) (si : Small b i) (sz : Fits b z) :
    Packed (place h xs.length i z) m a ((i,z)::xs) := by
  refine .cons (keep p len (Nat.le_refl _)) ok good ?_ (written len small_zero small_zero sz)
  unfold place
  rw [read_put _ _ _ len small_zero small_zero _ _ _ sz,ite_eq_right (by simp)]
  exact written len small_zero small_zero (nat_fits si)

theorem emitAt (front tail : List Code) (pc : Small b (front.length+3))
    (const : Low32.Const H.env) (pos : k<7) (key : Exact H e i) (coef : Exact H d z)
    (si : Small b i) (sz : Fits b z) :
    ∃D q,Run C I (front++cell k e d++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+4))) q ∧ q≤300 ∧ Same H D ∧
      D.main=place H.main k i z ∧ D.aux=place H.aux k i z := by
  let A := save H .ti i
  let B := save A .tj z
  let D : File b := ⟨place H.main k i z,place H.aux k i z,B.env⟩
  have f : Same H A := ⟨rfl,rfl,rfl,rfl,fun _ a _=>sameEnv H a _⟩
  have g : Same H B := f.trans ⟨rfl,rfl,rfl,rfl,fun _ _ b=>sameEnv A b _⟩
  have ent (j : Nat) (hj : j<4) := WordBootCell.embedded front (cell k e d) tail j hj
  have r (j : Nat) (hj : j<4) := pc.down (show front.length+j≤front.length+3 by omega)
  obtain ⟨t,v,h⟩ := key _ (Same.id H)
  obtain ⟨t',v',h'⟩ := coef _ f
  have r0 := compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.ti) (r 0 (by decide)) (ent 0 (by decide)) v (nat_fits si)
  have r1 := compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.tj) (r 1 (by decide)) (ent 1 (by decide)) v' sz
  have ki : atReg B.env .ti i := (sameEnv A (by decide : Reg.ti ≠ .tj) _).trans (ownEnv H .ti (nat_fits si))
  have kz : atReg B.env .tj z := ownEnv A .tj sz
  have dispatch (h) := store (H:=B) (h:=h) (g.const const) pos ki kz
  have r2 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=false) (c:=emit k)
    (r 2 (by decide)) (ent 2 (by decide)) (dispatch H.main)
  have r3 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B.save false D.main) (l:=true) (c:=emit k)
    pc (ent 3 (by decide)) (dispatch H.aux)
  exact ⟨D,_,.more r0 (.more r1 (.more r2 (.one r3))),by omega,⟨rfl,rfl,rfl,rfl,g.env⟩,rfl,rfl⟩

inductive Feed (H : File b) : List (Expr × Expr) → Terms Nat → Prop
  | nil : Feed H [] []
  | cons {e : Expr} {i : Nat} {d : Expr} {z : Int} {es : List (Expr × Expr)} {xs : Terms Nat} : Exact H e i → Exact H d z → Feed H es xs → Feed H ((e,d)::es) ((i,z)::xs)

def generate : List (Expr × Expr) → List Code
  | [] => [.lit .ti 0]
  | (e,d)::es => generate es ++ cell es.length e d

theorem len (es : List (Expr × Expr)) : (generate es).length=1+4*es.length := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    rcases x with ⟨e,d⟩
    rw [generate,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_assoc]
    rfl

theorem Feed.len (v : Feed H es xs) : es.length=xs.length := by
  induction v with
  | nil => rfl
  | cons _ _ _ prev => rw [List.length_cons,List.length_cons,prev]

theorem pack (front tail : List Code) (pc : Small b (front.length+4*es.length))
    (const : Low32.Const H.env) (max : Small b m) (space : Small b a)
    (limit : xs.length≤7) (feed : Feed H es xs) (legal : ∀x∈xs,x.1<m ∧ x.2.natAbs≤a) :
    ∃D q,Run C I (front++generate es++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+(generate es).length))) q ∧ q≤1+300*es.length ∧ Same H D ∧
      Packed D.main m a xs ∧ Packed D.aux m a xs := by
  induction feed generalizing tail with
  | nil =>
    let A := save H .ti 0
    have step := WordBootWeightInit.litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.ti)
      (pc.down (show front.length+0≤front.length+4*([]:List (Expr×Expr)).length by simp))
      (WordBootCell.embedded front (generate []) tail 0 (by decide)) fits_zero
    exact ⟨A,_,.one step,by decide,⟨rfl,rfl,rfl,rfl,fun _ a _=>sameEnv H a _⟩,.nil,.nil⟩
  | @cons e i d z es xs key coef ready ih =>
    obtain ⟨⟨ok,good⟩,rest⟩ := List.forall_mem_cons.mp legal
    have le : xs.length<7 := limit
    have sz := ready.len
    let suffix := cell es.length e d
    rw [List.length_cons] at pc
    obtain ⟨A,t,r0,t0,p,m0,a0⟩ := ih (suffix++tail) (pc.down (by omega)) (by omega) rest
    have site : Small b ((front++generate es).length+3) :=
      pc.down (by rw [List.length_append,len];omega)
    have si := max.down (Nat.le_of_lt ok)
    have sig : Fits b z := space.down good
    obtain ⟨D,q,r1,t1,f,m1,a1⟩ := emitAt (C:=C) (I:=I) (σ:=σ) (H:=A) (e:=e) (d:=d) (k:=es.length)
      (front++generate es) tail site (p.const const) (by omega)
      (fun _ s=>key _ (p.trans s)) (fun _ s=>coef _ (p.trans s)) si sig
    rw [List.length_append] at r1
    rw [generate,List.length_append,←Nat.add_assoc]
    simp only [suffix,List.append_assoc] at r0 r1 ⊢
    refine ⟨D,_,r0.append r1,by rw [List.length_cons];omega,p.trans f,?_,?_⟩
    · rw [m1,sz];exact extend m0 ok good (const.space.down (by omega)) si sig
    rw [a1,sz];exact extend a0 ok good (const.space.down (by omega)) si sig

#print axioms pack
end WordRAM.Native.Dynamic
